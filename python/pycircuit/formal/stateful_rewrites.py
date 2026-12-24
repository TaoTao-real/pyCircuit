"""Guarded stateful rewrite engine, 3-stage 4-state UseSiteChecker, and receipt.lock.

Implements the online half of the decoupled Rattle/OptiLean-style verification
architecture:

1. Offline parameterized soundness proofs live in ``formal-model/PycHwModel``
   (Lean 4, zero ``sorry``, 3-plane 4-state Kleene semantics) and are exported
   declaratively in ``python/pycircuit/formal/rules/rule_pack.json``.
2. Online compile-time application runs with **zero LLM calls and zero Lean 4
   runtime overhead**:
   - Stage 1: SSA structural precondition check + ``contract`` policy & 7nm
     cost-model gating (``< 5 ms``).
   - Stage 2: Single-circuit 4-state semantic precondition & non-vacuity check
     on ``old_graph``.
   - Stage 3: Instantiated 1-step 3-plane 4-state ``relation(old, new)``
     translation-validation miter in ``QF_ABV`` Z3 (``< 200 ms``), pulling both
     the idiom matcher and the graph rewriter out of the Trusted Computing Base.
3. Verified applications are cached in ``receipt.lock`` keyed by
   ``(rule_id, rule_pack_sha256, params, transitive_cone_digests, policy)`` for
   ``< 5 ms`` incremental replay and instant cross-cycle invalidation.
"""

from __future__ import annotations

import copy
import hashlib
import json
import time
from collections import deque
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from types import ModuleType
from typing import Literal

from .contracts import _load_z3
from .graph_loader import (
    FourStateTableVec,
    FourStateVec,
    GfirStepGraph,
    SourceSpanRecord,
    _compute_transitive_cone_digests,
    _decode_pattern4_ints,
    _resize_bv,
)

RULE_PACK_SCHEMA = "pycircuit-stateful-rule-pack-v1"
RECEIPT_LOCK_SCHEMA = "pycircuit-stateful-rewrite-receipt-lock-v1"
REWRITE_AUDIT_SCHEMA = "pycircuit-stateful-rewrite-audit-v1"

OptimizationGoal = Literal["balanced", "fmax"]


def _sha256_hex(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _default_rule_pack_path() -> Path:
    return Path(__file__).resolve().parent / "rules" / "rule_pack.json"


@dataclass(frozen=True)
class RulePackManifest:
    schema: str
    hw_model: Mapping[str, object]
    rules: Mapping[str, Mapping[str, object]]
    sha256: str
    path: str


def load_rule_pack(path: str | Path | None = None) -> RulePackManifest:
    """Load and hash-pin the static ``rule_pack.json`` manifest."""

    target = (
        Path(path).resolve(strict=True)
        if path is not None
        else _default_rule_pack_path()
    )
    raw_bytes = target.read_bytes()
    digest = hashlib.sha256(raw_bytes).hexdigest()
    payload = json.loads(raw_bytes.decode("utf-8"))
    if not isinstance(payload, dict) or payload.get("schema") != RULE_PACK_SCHEMA:
        raise ValueError(f"unsupported rule pack schema in {target}")
    raw_rules = payload.get("rules")
    if not isinstance(raw_rules, list) or not raw_rules:
        raise ValueError("rule_pack.json must contain a non-empty rules list")
    by_id: dict[str, Mapping[str, object]] = {}
    for entry in raw_rules:
        if not isinstance(entry, dict) or "rule_id" not in entry:
            raise ValueError("malformed rule entry in rule_pack.json")
        by_id[str(entry["rule_id"])] = entry
    hw_model = payload.get("hw_model", {})
    if not isinstance(hw_model, dict):
        raise ValueError("hw_model in rule_pack.json must be an object")
    return RulePackManifest(
        schema=RULE_PACK_SCHEMA,
        hw_model=hw_model,
        rules=by_id,
        sha256=digest,
        path=str(target),
    )


@dataclass(frozen=True)
class RewriteObligationResult:
    stage: str
    name: str
    status: Literal["PROVED", "FAILED", "SKIPPED"]
    elapsed_ms: float
    counterexample: Mapping[str, str] | None = None
    detail: str = ""

    def to_dict(self) -> dict[str, object]:
        out: dict[str, object] = {
            "stage": self.stage,
            "name": self.name,
            "status": self.status,
            "elapsed_ms": round(self.elapsed_ms, 3),
        }
        if self.detail:
            out["detail"] = self.detail
        if self.counterexample is not None:
            out["counterexample"] = dict(self.counterexample)
        return out


@dataclass(frozen=True)
class StatefulRewriteAuditEntry:
    rule_id: str
    lean_theorem: str
    target_region: str
    parameters: Mapping[str, int]
    status: Literal[
        "VERIFIED_APPLIED",
        "VERIFIED_CACHED",
        "REJECTED_CONTRACT",
        "REJECTED_COST_MODEL",
        "REJECTED_PRECONDITION",
        "REJECTED_MITER",
    ]
    reason_code: str
    rewrite_policy: str
    optimization_goal: str
    cache_key: str
    cache_hit: bool
    elapsed_ms: float
    old_subgraph_digest: str
    new_subgraph_digest: str | None
    transitive_cone_digests: Mapping[str, str]
    obligations: tuple[RewriteObligationResult, ...] = ()
    offending_span: SourceSpanRecord | None = None
    notes: str = ""

    @property
    def applied(self) -> bool:
        return self.status in ("VERIFIED_APPLIED", "VERIFIED_CACHED")

    def to_dict(self) -> dict[str, object]:
        out: dict[str, object] = {
            "rule_id": self.rule_id,
            "lean_theorem": self.lean_theorem,
            "target_region": self.target_region,
            "parameters": dict(self.parameters),
            "status": self.status,
            "applied": self.applied,
            "reason_code": self.reason_code,
            "rewrite_policy": self.rewrite_policy,
            "optimization_goal": self.optimization_goal,
            "cache_key": self.cache_key,
            "cache_hit": self.cache_hit,
            "elapsed_ms": round(self.elapsed_ms, 3),
            "old_subgraph_digest": self.old_subgraph_digest,
            "new_subgraph_digest": self.new_subgraph_digest,
            "transitive_cone_digests": dict(self.transitive_cone_digests),
            "obligations": [ob.to_dict() for ob in self.obligations],
        }
        if self.offending_span is not None:
            out["offending_span"] = {
                "path": self.offending_span.path,
                "line": self.offending_span.line,
                "column": self.offending_span.column,
                "end_line": self.offending_span.end_line,
                "end_column": self.offending_span.end_column,
            }
        if self.notes:
            out["notes"] = self.notes
        return out


@dataclass(frozen=True)
class StatefulRewriteSessionResult:
    subject: str
    rule_pack_sha256: str
    effective_rewrite_policy: str
    optimization_goal: str
    initial_graph: GfirStepGraph
    final_graph: GfirStepGraph
    entries: tuple[StatefulRewriteAuditEntry, ...]
    total_elapsed_ms: float

    @property
    def applied_count(self) -> int:
        return sum(1 for e in self.entries if e.applied)

    @property
    def rejected_count(self) -> int:
        return sum(1 for e in self.entries if not e.applied)

    def to_audit_dict(self) -> dict[str, object]:
        return {
            "schema": REWRITE_AUDIT_SCHEMA,
            "subject": self.subject,
            "rule_pack_sha256": self.rule_pack_sha256,
            "effective_rewrite_policy": self.effective_rewrite_policy,
            "optimization_goal": self.optimization_goal,
            "applied_count": self.applied_count,
            "rejected_count": self.rejected_count,
            "total_elapsed_ms": round(self.total_elapsed_ms, 3),
            "initial_subgraph_digest": self.initial_graph.subgraph_digest,
            "final_subgraph_digest": self.final_graph.subgraph_digest,
            "contracts": dict(self.initial_graph.contracts),
            "entries": [e.to_dict() for e in self.entries],
        }


@dataclass
class ReceiptLockStore:
    """Persistent ``receipt.lock`` cache keyed by transitive state digests."""

    entries: dict[str, dict[str, object]] = field(default_factory=dict)

    @classmethod
    def load(cls, path: str | Path) -> ReceiptLockStore:
        p = Path(path)
        if not p.is_file():
            return cls()
        payload = json.loads(p.read_text(encoding="utf-8"))
        if (
            not isinstance(payload, dict)
            or payload.get("schema") != RECEIPT_LOCK_SCHEMA
        ):
            raise ValueError(f"invalid receipt.lock schema in {p}")
        raw_entries = payload.get("entries", {})
        if not isinstance(raw_entries, dict):
            raise ValueError(f"invalid receipt.lock entries in {p}")
        return cls(entries={str(k): dict(v) for k, v in raw_entries.items()})

    def save(self, path: str | Path) -> None:
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "schema": RECEIPT_LOCK_SCHEMA,
            "entries": dict(sorted(self.entries.items())),
        }
        p.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    def lookup(
        self,
        *,
        cache_key: str,
        rule_pack_sha256: str,
        transitive_digests: Mapping[str, str],
    ) -> dict[str, object] | None:
        rec = self.entries.get(cache_key)
        if rec is None:
            return None
        if rec.get("rule_pack_sha256") != rule_pack_sha256:
            return None
        if rec.get("transitive_cone_digests") != dict(transitive_digests):
            return None
        if rec.get("status") != "VERIFIED_APPLIED":
            return None
        return rec

    def record(
        self, entry: StatefulRewriteAuditEntry, *, rule_pack_sha256: str
    ) -> None:
        if entry.status != "VERIFIED_APPLIED":
            return
        self.entries[entry.cache_key] = {
            "rule_id": entry.rule_id,
            "lean_theorem": entry.lean_theorem,
            "target_region": entry.target_region,
            "parameters": dict(entry.parameters),
            "rule_pack_sha256": rule_pack_sha256,
            "rewrite_policy": entry.rewrite_policy,
            "optimization_goal": entry.optimization_goal,
            "old_subgraph_digest": entry.old_subgraph_digest,
            "new_subgraph_digest": entry.new_subgraph_digest,
            "transitive_cone_digests": dict(entry.transitive_cone_digests),
            "status": "VERIFIED_APPLIED",
        }


# ---------------------------------------------------------------------------
# Graph Reachability, Digests & Z3 4-State Helpers
# ---------------------------------------------------------------------------


def _build_consumers(graph: GfirStepGraph) -> dict[str, list[str]]:
    consumers: dict[str, list[str]] = {nid: [] for nid in graph.nodes}
    for nid in graph.order:
        meta = graph.nodes[nid]
        for arg in meta.get("args", []):  # type: ignore[union-attr]
            consumers.setdefault(str(arg), []).append(nid)
    return consumers


def _backward_cone(graph: GfirStepGraph, root: str) -> set[str]:
    seen: set[str] = set()
    stack = [root]
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        meta = graph.nodes.get(cur)
        if meta is not None:
            for arg in meta.get("args", []):  # type: ignore[union-attr]
                stack.append(str(arg))
    return seen


def _forward_cone(consumers: Mapping[str, Sequence[str]], start: str) -> set[str]:
    seen: set[str] = set()
    q: deque[str] = deque([start])
    while q:
        cur = q.popleft()
        for nxt in consumers.get(cur, ()):
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    return seen


def _rebuild_graph(
    *,
    nodes: dict[str, dict[str, object]],
    tables: dict[str, dict[str, object]],
    init: dict[str, str],
    next_map: dict[str, str],
    outputs: dict[str, str],
    spans: Mapping[str, SourceSpanRecord],
    contracts: Mapping[str, Mapping[str, object]],
    four_state: bool,
    bit_slice_symmetric_inputs: tuple[str, ...] = (),
) -> GfirStepGraph:
    """Topologically order reachable/live nodes and recompute transitive digests."""

    visited: set[str] = set()
    order: list[str] = []

    def dfs(nid: str) -> None:
        if nid in visited or nid not in nodes:
            return
        visited.add(nid)
        meta = nodes[nid]
        op = str(meta["op"])
        if op in ("input", "state", "table_state"):
            return
        for arg in meta.get("args", []):  # type: ignore[union-attr]
            dfs(str(arg))
        order.append(nid)

    for nxt in next_map.values():
        dfs(nxt)
    for out_t in outputs.values():
        dfs(out_t)

    keep_nodes: dict[str, dict[str, object]] = {}
    for nid, meta in nodes.items():
        op = str(meta["op"])
        if op == "input":
            keep_nodes[nid] = dict(meta)
        elif op == "state":
            st = nid.removeprefix("q_")
            if st in init:
                keep_nodes[nid] = dict(meta)
        elif op == "table_state":
            st = nid.removeprefix("q_")
            if st in tables:
                keep_nodes[nid] = dict(meta)
    for nid in order:
        keep_nodes[nid] = dict(nodes[nid])

    digests: dict[str, str] = {}
    for nid, meta in keep_nodes.items():
        op = str(meta["op"])
        w = int(meta["width"])  # type: ignore[arg-type]
        if op == "input":
            digests[nid] = _sha256_hex(f"leaf:input:{nid}:{w}")
        elif op == "state":
            st = nid.removeprefix("q_")
            digests[nid] = _sha256_hex(f"leaf:state:{nid}:{w}:{init[st]}")
        elif op == "table_state":
            st = nid.removeprefix("q_")
            tinfo = tables[st]
            digests[nid] = _sha256_hex(
                f"leaf:table_state:{nid}:{w}:{tinfo['size']}:{tinfo['init_bits']}"
            )
    for nid in order:
        meta = keep_nodes[nid]
        op = str(meta["op"])
        w = int(meta["width"])  # type: ignore[arg-type]
        args = [str(a) for a in meta.get("args", [])]  # type: ignore[union-attr]
        extra = ""
        if "bits" in meta:
            extra = str(meta["bits"])
        elif "low" in meta:
            extra = str(meta["low"])
        elif "mode" in meta:
            extra = str(meta["mode"])
        elif "size" in meta:
            extra = str(meta["size"])
        seed = f"op:{op}:{w}:{extra}:" + ":".join(digests.get(a, a) for a in args)
        digests[nid] = _sha256_hex(seed)

    cones: dict[str, str] = {}
    for st, nxt in sorted(next_map.items()):
        cones[f"state:{st}"] = digests.get(nxt, _sha256_hex(nxt))
    for out_k, out_t in sorted(outputs.items()):
        cones[f"output:{out_k}"] = digests.get(out_t, _sha256_hex(out_t))
    mode_tag = "mode:4state|" if four_state else "mode:2state|"
    subgraph_digest = _sha256_hex(
        mode_tag + "|".join(f"{k}={v}" for k, v in sorted(cones.items()))
    )
    transitive = _compute_transitive_cone_digests(
        nodes=keep_nodes,
        tables=tables,
        init=init,
        next_map=next_map,
        outputs=outputs,
        cone_digests=cones,
        four_state=four_state,
    )

    raw_groups: dict[str, list[tuple[int, str]]] = {}
    for sname in init:
        idx = 0
        while idx < len(sname) and not sname[idx].isdigit():
            idx += 1
        if 0 < idx < len(sname):
            end = idx
            while end < len(sname) and sname[end].isdigit():
                end += 1
            pat = f"{sname[:idx]}*{sname[end:]}"
            raw_groups.setdefault(pat, []).append((int(sname[idx:end]), sname))
    state_groups = {
        pat: tuple(name for _, name in sorted(members))
        for pat, members in sorted(raw_groups.items())
        if len(members) >= 2
    }
    keep_spans = {nid: sp for nid, sp in spans.items() if nid in keep_nodes}
    return GfirStepGraph(
        nodes=keep_nodes,
        tables=tables,
        fifos=(),
        init=init,
        next_map=next_map,
        outputs=outputs,
        order=tuple(order),
        state_groups=state_groups,
        payload_only_inputs=(),
        bit_slice_symmetric_inputs=bit_slice_symmetric_inputs,
        subgraph_digest=subgraph_digest,
        cone_digests=cones,
        transitive_cone_digests=transitive,
        source_spans=keep_spans,
        contracts=dict(contracts),
        four_state=four_state,
    )


def _fs_is_known(z3: ModuleType, vec: FourStateVec) -> object:
    ones = z3.BitVecVal((1 << vec.width) - 1, vec.width)
    return z3.And(vec.known == ones, vec.z == z3.BitVecVal(0, vec.width))


def _fs_case_eq(z3: ModuleType, lhs: FourStateVec, rhs: FourStateVec) -> object:
    zeros = z3.BitVecVal(0, lhs.width)
    lhs_clean_z = lhs.z & ~lhs.known  # type: ignore[operator]
    rhs_clean_z = rhs.z & ~rhs.known  # type: ignore[operator]
    return z3.And(
        lhs.known == rhs.known,
        lhs_clean_z == rhs_clean_z,
        ((lhs.value ^ rhs.value) & lhs.known) == zeros,  # type: ignore[operator]
    )


def _fs_equals_pattern(z3: ModuleType, vec: FourStateVec, bits: str) -> object:
    v_i, k_i, z_i = _decode_pattern4_ints(bits, vec.width)
    target = FourStateVec(
        width=vec.width,
        value=z3.BitVecVal(v_i, vec.width),
        known=z3.BitVecVal(k_i, vec.width),
        z=z3.BitVecVal(z_i, vec.width),
    )
    return _fs_case_eq(z3, vec, target)


def _fs_ast_identical(lhs: FourStateVec, rhs: FourStateVec) -> bool:
    return lhs.value is rhs.value and lhs.known is rhs.known and lhs.z is rhs.z


def _fs_table_slot(
    z3: ModuleType, tbl: FourStateTableVec, idx_bv: object
) -> FourStateVec:
    norm_idx = (
        z3.BitVecVal(idx_bv, tbl.index_width)
        if isinstance(idx_bv, int)
        else _resize_bv(z3, idx_bv, tbl.index_width)
    )
    return tbl.read_known_inbounds(z3, norm_idx)


def _prove_z3(
    z3: ModuleType,
    *,
    stage: str,
    name: str,
    assumptions: Sequence[object],
    claim: object,
    model_symbols: Mapping[str, FourStateVec],
    timeout_ms: int = 10000,
) -> RewriteObligationResult:
    t0 = time.perf_counter()
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    for a in assumptions:
        solver.add(a)
    solver.add(z3.Not(claim))
    verdict = solver.check()
    elapsed = (time.perf_counter() - t0) * 1000.0
    if verdict == z3.unsat:
        return RewriteObligationResult(
            stage=stage, name=name, status="PROVED", elapsed_ms=elapsed
        )
    cex: dict[str, str] = {"solver_verdict": str(verdict)}
    if verdict == z3.sat:
        model = solver.model()
        for label, fs in list(model_symbols.items())[:12]:
            mv = model.eval(fs.value, model_completion=True)
            mk = model.eval(fs.known, model_completion=True)
            cex[label] = f"val={mv},known={mk}"
    return RewriteObligationResult(
        stage=stage,
        name=name,
        status="FAILED",
        elapsed_ms=elapsed,
        counterexample=cex,
    )


def _check_non_vacuity(
    z3: ModuleType,
    *,
    name: str,
    assumptions: Sequence[object],
    timeout_ms: int = 10000,
) -> RewriteObligationResult:
    t0 = time.perf_counter()
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    for a in assumptions:
        solver.add(a)
    verdict = solver.check()
    elapsed = (time.perf_counter() - t0) * 1000.0
    if verdict == z3.sat:
        return RewriteObligationResult(
            stage="stage2_semantic", name=name, status="PROVED", elapsed_ms=elapsed
        )
    return RewriteObligationResult(
        stage="stage2_semantic",
        name=name,
        status="FAILED",
        elapsed_ms=elapsed,
        detail=f"inductive assumptions were vacuous ({verdict})",
    )


def _effective_rewrite_policy(
    graph: GfirStepGraph,
) -> tuple[str, SourceSpanRecord | None, str]:
    policy = "lockstep"
    for scope, cdict in sorted(graph.contracts.items()):
        rp = str(cdict.get("rewrite_policy", ""))
        if rp == "forbid":
            line = int(cdict.get("line", 1))  # type: ignore[arg-type]
            sym = str(cdict.get("symbol", scope))
            any_path = next(
                (sp.path for sp in graph.source_spans.values()),
                "<module>",
            )
            span = SourceSpanRecord(
                path=any_path, line=line, column=1, end_line=line, end_column=1
            )
            return "forbid", span, f"{scope} ({sym} at line {line})"
        if rp == "elastic":
            policy = "elastic"
    return policy, None, ""


def _compute_cache_key(
    *,
    rule_id: str,
    rule_pack_sha256: str,
    params: Mapping[str, int],
    rewrite_policy: str,
    optimization_goal: str,
    transitive_digests: Mapping[str, str],
) -> str:
    payload = json.dumps(
        {
            "rule_id": rule_id,
            "rule_pack_sha256": rule_pack_sha256,
            "params": dict(sorted(params.items())),
            "rewrite_policy": rewrite_policy,
            "optimization_goal": optimization_goal,
            "transitive_digests": dict(sorted(transitive_digests.items())),
        },
        sort_keys=True,
    )
    return _sha256_hex(payload)


# ---------------------------------------------------------------------------
# Rule R4: mask_isolated_unreset_table
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _R4Candidate:
    table_name: str
    mask_state: str | None
    n_rows: int
    elem_width: int
    has_zero_init: bool
    has_splat_clear: bool
    unmasked_read_span: SourceSpanRecord | None


def _discover_r4_candidates(graph: GfirStepGraph) -> list[_R4Candidate]:
    if not graph.tables:
        return []
    consumers = _build_consumers(graph)
    results: list[_R4Candidate] = []

    for tname, tinfo in sorted(graph.tables.items()):
        if tname.startswith("__q_"):
            # Internal lowered queue memory is already an unreset ring array.
            continue
        n_rows = int(tinfo["size"])  # type: ignore[arg-type]
        elem_w = int(tinfo["element_width"])  # type: ignore[arg-type]
        init_bits = str(tinfo.get("init_bits", "0" * elem_w))
        has_zero_init = "x" not in init_bits.lower() and "z" not in init_bits.lower()

        nxt_cone = _backward_cone(graph, graph.next_map[tname])
        has_splat_clear = any(
            str(graph.nodes[nid]["op"]) == "table_const"
            and str(graph.nodes[nid].get("table", "")) == tname
            for nid in nxt_cone
            if nid in graph.nodes
        )
        if not has_zero_init and not has_splat_clear:
            continue

        # Locate companion valid/seen bitmap scalar state (width >= n_rows, zero-init).
        candidate_masks: list[str] = []
        for st_name, st_init in sorted(graph.init.items()):
            q_nid = f"q_{st_name}"
            st_w = int(graph.nodes[q_nid]["width"])  # type: ignore[arg-type]
            if st_w >= n_rows and set(st_init) <= {"0"}:
                candidate_masks.append(st_name)

        # Find all table_read sites consuming q_{tname}.
        q_tbl = f"q_{tname}"
        read_nodes = [
            nid
            for nid in consumers.get(q_tbl, ())
            if str(graph.nodes[nid]["op"]) == "table_read"
        ]
        chosen_mask: str | None = None
        unmasked_span: SourceSpanRecord | None = None

        for m_st in candidate_masks:
            m_fwd = _forward_cone(consumers, f"q_{m_st}")
            # Every read node's forward cone to outputs/states must intersect a select
            # whose condition depends on q_{m_st}.
            all_guarded = True
            for rn in read_nodes:
                r_fwd = _forward_cone(consumers, rn)
                guarded_here = any(
                    str(graph.nodes[sn]["op"]) == "select"
                    and str(graph.nodes[sn]["args"][0]) in m_fwd  # type: ignore[index]
                    for sn in r_fwd
                )
                if not guarded_here:
                    all_guarded = False
                    break
            if all_guarded and read_nodes:
                chosen_mask = m_st
                break

        if chosen_mask is None:
            chosen_mask = candidate_masks[0] if candidate_masks else None
            for rn in read_nodes:
                unmasked_span = graph.source_spans.get(rn)
                break

        results.append(
            _R4Candidate(
                table_name=tname,
                mask_state=chosen_mask,
                n_rows=n_rows,
                elem_width=elem_w,
                has_zero_init=has_zero_init,
                has_splat_clear=has_splat_clear,
                unmasked_read_span=unmasked_span,
            )
        )
    return results


def _rewrite_r4_graph(graph: GfirStepGraph, cand: _R4Candidate) -> GfirStepGraph:
    nodes = copy.deepcopy(graph.nodes)
    tables = copy.deepcopy(graph.tables)
    init = dict(graph.init)
    next_map = dict(graph.next_map)
    outputs = dict(graph.outputs)

    tname = cand.table_name
    elem_w = cand.elem_width
    tables[tname]["init_bits"] = "x" * elem_w

    # Strip synchronous full-table splat-clear mux arms by routing table_const
    # back to committed q_{tname} so no full-array reset/clear mux remains.
    q_tbl = f"q_{tname}"
    splat_ids = {
        nid
        for nid, meta in nodes.items()
        if str(meta["op"]) == "table_const" and str(meta.get("table", "")) == tname
    }
    if splat_ids:
        for meta in nodes.values():
            if str(meta["op"]) in ("table_select", "table_store"):
                old_args = [str(a) for a in meta.get("args", [])]  # type: ignore[union-attr]
                meta["args"] = [q_tbl if a in splat_ids else a for a in old_args]
        if next_map[tname] in splat_ids:
            next_map[tname] = q_tbl

    return _rebuild_graph(
        nodes=nodes,
        tables=tables,
        init=init,
        next_map=next_map,
        outputs=outputs,
        spans=graph.source_spans,
        contracts=graph.contracts,
        four_state=True,
        bit_slice_symmetric_inputs=graph.bit_slice_symmetric_inputs,
    )


def _verify_r4_use_site(
    old_graph: GfirStepGraph,
    new_graph: GfirStepGraph,
    cand: _R4Candidate,
) -> tuple[bool, str, tuple[RewriteObligationResult, ...], SourceSpanRecord | None]:
    obs: list[RewriteObligationResult] = []
    t0 = time.perf_counter()

    if cand.mask_state is None:
        obs.append(
            RewriteObligationResult(
                stage="stage1_structural",
                name="companion_valid_bitmap_exists",
                status="FAILED",
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                detail=f"no companion valid/seen bitmap found for table {cand.table_name!r}",
            )
        )
        return (
            False,
            "STRUCTURAL_PRECONDITION_FAILED",
            tuple(obs),
            cand.unmasked_read_span,
        )

    obs.append(
        RewriteObligationResult(
            stage="stage1_structural",
            name="companion_valid_bitmap_exists",
            status="PROVED",
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            detail=f"matched bitmap {cand.mask_state!r} for table {cand.table_name!r}",
        )
    )

    if cand.unmasked_read_span is not None:
        obs.append(
            RewriteObligationResult(
                stage="stage1_structural",
                name="all_table_reads_masked_by_bitmap",
                status="FAILED",
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                detail=f"table {cand.table_name!r} has read not guarded by {cand.mask_state!r}",
            )
        )
        return (
            False,
            "STRUCTURAL_PRECONDITION_FAILED",
            tuple(obs),
            cand.unmasked_read_span,
        )

    obs.append(
        RewriteObligationResult(
            stage="stage1_structural",
            name="all_table_reads_masked_by_bitmap",
            status="PROVED",
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        )
    )

    z3 = _load_z3()
    tname = cand.table_name
    mname = cand.mask_state
    n_rows = cand.n_rows
    idx_w = int(old_graph.tables[tname]["index_width"])  # type: ignore[arg-type]
    enc_old = old_graph.build_z3_step(
        four_state=True,
        state_symbol_prefix="old_",
        prefixed_states={tname},
    )
    enc_new = new_graph.build_z3_step(
        four_state=True,
        state_symbol_prefix="new_",
        prefixed_states={tname},
    )

    old_mask: FourStateVec = enc_old.states[mname]  # type: ignore[assignment]
    new_mask: FourStateVec = enc_new.states[mname]  # type: ignore[assignment]
    old_next_mask: FourStateVec = enc_old.next_states[mname]  # type: ignore[assignment]
    new_next_mask: FourStateVec = enc_new.next_states[mname]  # type: ignore[assignment]

    old_tbl: FourStateTableVec = enc_old.tables[tname]  # type: ignore[assignment]
    new_tbl: FourStateTableVec = enc_new.tables[tname]  # type: ignore[assignment]
    old_next_tbl: FourStateTableVec = enc_old.next_tables[tname]  # type: ignore[assignment]
    new_next_tbl: FourStateTableVec = enc_new.next_tables[tname]  # type: ignore[assignment]

    known_inputs = [
        _fs_is_known(z3, fs_in)  # type: ignore[arg-type]
        for fs_in in enc_old.inputs.values()
    ]

    # Auxiliary untouched states share pre-state Z3 symbols; only states whose
    # next-state cone actually depends on `q_{tname}` need post-state equality checks!
    other_rel: list[object] = []
    other_next_rel: list[object] = []
    for st in old_graph.init:
        if st == mname:
            continue
        s_o: FourStateVec = enc_old.states[st]  # type: ignore[assignment]
        ns_o: FourStateVec = enc_old.next_states[st]  # type: ignore[assignment]
        ns_n: FourStateVec = enc_new.next_states[st]  # type: ignore[assignment]
        other_rel.append(_fs_is_known(z3, s_o))
        if not _fs_ast_identical(ns_o, ns_n):
            other_next_rel.append(_fs_is_known(z3, ns_o))
            other_next_rel.append(_fs_case_eq(z3, ns_o, ns_n))
        if st.startswith("__q_") and st.endswith("_head"):
            q_mem_key = st[: -len("_head")] + "_mem"
            if q_mem_key in old_graph.tables:
                q_depth = int(old_graph.tables[q_mem_key]["size"])  # type: ignore[arg-type]
                other_rel.append(
                    z3.ULT(
                        z3.ZeroExt(1, s_o.value),
                        z3.BitVecVal(q_depth, s_o.width + 1),
                    )
                )
        if st.startswith("__q_") and st.endswith("_tail"):
            q_mem_key = st[: -len("_tail")] + "_mem"
            if q_mem_key in old_graph.tables:
                q_depth = int(old_graph.tables[q_mem_key]["size"])  # type: ignore[arg-type]
                other_rel.append(
                    z3.ULT(
                        z3.ZeroExt(1, s_o.value),
                        z3.BitVecVal(q_depth, s_o.width + 1),
                    )
                )

    for aux_t, aux_info in old_graph.tables.items():
        if aux_t == tname:
            continue
        aux_sz = int(aux_info["size"])  # type: ignore[arg-type]
        at_o: FourStateTableVec = enc_old.tables[aux_t]  # type: ignore[assignment]
        nat_o: FourStateTableVec = enc_old.next_tables[aux_t]  # type: ignore[assignment]
        nat_n: FourStateTableVec = enc_new.next_tables[aux_t]  # type: ignore[assignment]
        for j in range(aux_sz):
            slot_o = _fs_table_slot(z3, at_o, j)
            nslot_o = _fs_table_slot(z3, nat_o, j)
            nslot_n = _fs_table_slot(z3, nat_n, j)
            other_rel.append(_fs_is_known(z3, slot_o))
            if not _fs_ast_identical(nslot_o, nslot_n):
                other_next_rel.append(_fs_is_known(z3, nslot_o))
                other_next_rel.append(_fs_case_eq(z3, nslot_o, nslot_n))

    # Skolem symbolic slot witness + active read/store index instantiation (O(#ports) in N!).
    sk_idx = z3.BitVec("sk_r4_post_idx", idx_w)
    sk_in_bounds = z3.ULT(z3.ZeroExt(1, sk_idx), z3.BitVecVal(n_rows, idx_w + 1))
    consumers = _build_consumers(old_graph)
    tbl_chain = {f"q_{tname}"} | {
        nid
        for nid in _forward_cone(consumers, f"q_{tname}")
        if str(old_graph.nodes[nid]["op"]) in ("table_store", "table_select")
    }
    access_indices: list[object] = [sk_idx]
    for meta in old_graph.nodes.values():
        op = str(meta["op"])
        if op in ("table_read", "table_store"):
            raw_args = [str(a) for a in meta.get("args", [])]  # type: ignore[union-attr]
            if raw_args and raw_args[0] in tbl_chain:
                idx_term: FourStateVec = enc_old.terms[raw_args[1]]  # type: ignore[assignment]
                access_indices.append(_resize_bv(z3, idx_term.value, idx_w))

    one1 = z3.BitVecVal(1, 1)

    def rel_at_slot(
        m_n: FourStateVec,
        t_o: FourStateTableVec,
        t_n: FourStateTableVec,
        slot_bv: object,
    ) -> object:
        in_b = z3.ULT(z3.ZeroExt(1, slot_bv), z3.BitVecVal(n_rows, idx_w + 1))
        shifted = z3.LShR(m_n.value, _resize_bv(z3, slot_bv, m_n.width))
        bit_set = z3.Extract(0, 0, shifted) == one1
        elem_o = _fs_table_slot(z3, t_o, slot_bv)
        elem_n = _fs_table_slot(z3, t_n, slot_bv)
        return z3.Implies(
            z3.And(in_b, bit_set),
            z3.And(_fs_is_known(z3, elem_n), _fs_case_eq(z3, elem_o, elem_n)),
        )

    rel_pre = z3.And(
        _fs_is_known(z3, old_mask),
        _fs_is_known(z3, new_mask),
        _fs_case_eq(z3, old_mask, new_mask),
        *[rel_at_slot(new_mask, old_tbl, new_tbl, s_bv) for s_bv in access_indices],
    )
    rel_post_skolem = z3.And(
        _fs_is_known(z3, old_next_mask),
        _fs_is_known(z3, new_next_mask),
        _fs_case_eq(z3, old_next_mask, new_next_mask),
        rel_at_slot(new_next_mask, old_next_tbl, new_next_tbl, sk_idx),
    )

    base_assumptions = [
        *enc_old.well_formed,
        *enc_new.well_formed,
        *known_inputs,
        *other_rel,
        sk_in_bounds,
        rel_pre,
    ]
    model_syms: dict[str, FourStateVec] = {
        f"old.{mname}": old_mask,
        f"new.{mname}": new_mask,
        **{f"in.{k}": v for k, v in enc_old.inputs.items()},  # type: ignore[misc]
    }

    # Stage 2a: Non-vacuity (require mask != 0 to witness active valid slots!).
    non_vac = _check_non_vacuity(
        z3,
        name="relation_and_precondition_non_vacuous",
        assumptions=[
            *base_assumptions,
            old_mask.value != z3.BitVecVal(0, old_mask.width),
        ],
    )
    obs.append(non_vac)
    if non_vac.status != "PROVED":
        return False, "SEMANTIC_PRECONDITION_FAILED", tuple(obs), None

    # Stage 2b: Mask remains 4-state known across step.
    mask_known_ob = _prove_z3(
        z3,
        stage="stage2_semantic",
        name="mask_always_four_state_known",
        assumptions=base_assumptions,
        claim=_fs_is_known(z3, old_next_mask),
        model_symbols=model_syms,
    )
    obs.append(mask_known_ob)
    if mask_known_ob.status != "PROVED":
        return False, "SEMANTIC_PRECONDITION_FAILED", tuple(obs), None

    # Stage 3a: Init establishes MaskTableRel EVEN WITH arbitrary 4-state X/Z new_tbl!
    init_assumptions: list[object] = [
        *enc_old.well_formed,
        *enc_new.well_formed,
        sk_in_bounds,
    ]
    for st, bits in old_graph.init.items():
        init_assumptions.append(_fs_equals_pattern(z3, enc_old.states[st], bits))  # type: ignore[arg-type]
    for st, bits in new_graph.init.items():
        init_assumptions.append(_fs_equals_pattern(z3, enc_new.states[st], bits))  # type: ignore[arg-type]
    init_assumptions.append(
        _fs_equals_pattern(
            z3,
            _fs_table_slot(z3, old_tbl, sk_idx),
            str(old_graph.tables[tname]["init_bits"]),
        )
    )
    for tbl_k, tinfo_k in old_graph.tables.items():
        if tbl_k == tname:
            continue
        ibits = str(tinfo_k["init_bits"])
        sz_k = int(tinfo_k["size"])  # type: ignore[arg-type]
        for j in range(sz_k):
            init_assumptions.append(
                _fs_equals_pattern(
                    z3,
                    _fs_table_slot(z3, enc_old.tables[tbl_k], j),  # type: ignore[arg-type]
                    ibits,
                )
            )

    init_claim = z3.And(
        _fs_is_known(z3, old_mask),
        _fs_is_known(z3, new_mask),
        _fs_case_eq(z3, old_mask, new_mask),
        rel_at_slot(new_mask, old_tbl, new_tbl, sk_idx),
        *other_rel,
    )
    init_ob = _prove_z3(
        z3,
        stage="stage3_miter",
        name="init_establishes_four_state_relation",
        assumptions=init_assumptions,
        claim=init_claim,
        model_symbols=model_syms,
    )
    obs.append(init_ob)
    if init_ob.status != "PROVED":
        return False, "TRANSLATION_VALIDATION_FAILED", tuple(obs), None

    # Stage 3b: 1-step preservation of MaskTableRel (at arbitrary Skolem slot) + changed states.
    step_ob = _prove_z3(
        z3,
        stage="stage3_miter",
        name="step_preserves_four_state_relation",
        assumptions=base_assumptions,
        claim=z3.And(rel_post_skolem, *other_next_rel),
        model_symbols=model_syms,
    )
    obs.append(step_ob)
    if step_ob.status != "PROVED":
        return False, "TRANSLATION_VALIDATION_FAILED", tuple(obs), None

    # Stage 3c: Every observable module output is 4-state case_eq (zero X leak!).
    out_claims = [
        _fs_case_eq(
            z3,
            enc_old.outputs[out_k],  # type: ignore[arg-type]
            enc_new.outputs[out_k],  # type: ignore[arg-type]
        )
        for out_k in sorted(old_graph.outputs)
        if not _fs_ast_identical(
            enc_old.outputs[out_k],  # type: ignore[arg-type]
            enc_new.outputs[out_k],  # type: ignore[arg-type]
        )
    ]
    out_ob = _prove_z3(
        z3,
        stage="stage3_miter",
        name="outputs_four_state_case_eq_no_x_leak",
        assumptions=base_assumptions,
        claim=z3.And(*out_claims) if out_claims else z3.BoolVal(True),
        model_symbols=model_syms,
    )
    obs.append(out_ob)
    if out_ob.status != "PROVED":
        return False, "TRANSLATION_VALIDATION_FAILED", tuple(obs), None

    return True, "OK", tuple(obs), None


# ---------------------------------------------------------------------------
# Rule R2: shift_to_ring_fifo
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _R2Candidate:
    group_pattern: str
    slot_states: tuple[str, ...]
    valid_slot_states: tuple[str, ...]
    count_state: str | None
    n_slots: int
    elem_width: int
    in_data_term: str | None
    in_valid_term: str | None
    out_ready_term: str | None
    clear_term: str | None
    supports_full_simultaneous_push_pop: bool
    illegal_middle_read_span: SourceSpanRecord | None


def _discover_r2_candidates(graph: GfirStepGraph) -> list[_R2Candidate]:
    if not graph.state_groups:
        return []
    consumers = _build_consumers(graph)

    # Separate data slot groups from thermometer valid groups (e.g. s*_data vs s*_valid).
    valid_groups: dict[int, tuple[str, ...]] = {}
    data_groups: list[tuple[str, tuple[str, ...]]] = []
    for pat, members in sorted(graph.state_groups.items()):
        first_w = int(graph.nodes[f"q_{members[0]}"]["width"])  # type: ignore[arg-type]
        if pat.endswith("_valid") and first_w == 1:
            valid_groups[len(members)] = members
        else:
            data_groups.append((pat, members))

    results: list[_R2Candidate] = []
    for pat, slots in data_groups:
        n_slots = len(slots)
        if n_slots < 2:
            continue
        widths = {int(graph.nodes[f"q_{s}"]["width"]) for s in slots}  # type: ignore[arg-type]
        if len(widths) != 1:
            continue
        elem_w = next(iter(widths))
        companion_valids = valid_groups.get(n_slots, ())

        # Check fifo_head_read_only: q_{slots[i]} for i >= 1 must ONLY feed
        # next_map[slots[i-1]] and next_map[slots[i]]!
        output_cones = {
            out_k: _backward_cone(graph, out_t)
            for out_k, out_t in graph.outputs.items()
        }
        next_cones = {
            st: _backward_cone(graph, nxt_t) for st, nxt_t in graph.next_map.items()
        }
        illegal_span: SourceSpanRecord | None = None
        for idx in range(1, n_slots):
            q_slot = f"q_{slots[idx]}"
            allowed_states = {slots[idx - 1], slots[idx]}
            for out_cone in output_cones.values():
                if q_slot in out_cone:
                    direct = consumers.get(q_slot, [q_slot])[0]
                    illegal_span = graph.source_spans.get(
                        direct, graph.source_spans.get(q_slot)
                    )
                    break
            if illegal_span is not None:
                break
            for st_other, st_cone in next_cones.items():
                if st_other not in allowed_states and q_slot in st_cone:
                    direct = consumers.get(q_slot, [q_slot])[0]
                    illegal_span = graph.source_spans.get(
                        direct, graph.source_spans.get(q_slot)
                    )
                    break
            if illegal_span is not None:
                break

        # Locate count state if present.
        excluded = set(slots) | set(companion_valids)
        min_cnt_w = max(1, n_slots.bit_length())
        count_state: str | None = None
        for st_name in sorted(graph.init):
            if st_name in excluded or st_name.startswith("__q_"):
                continue
            w_st = int(graph.nodes[f"q_{st_name}"]["width"])  # type: ignore[arg-type]
            if w_st >= min_cnt_w and set(graph.init[st_name]) <= {"0"}:
                if (
                    "count" in st_name
                    or "cnt" in st_name
                    or "occ" in st_name
                    or count_state is None
                ):
                    count_state = st_name

        # Locate payload data input & 1-bit handshake inputs.
        in_data_term: str | None = None
        in_valid_term: str | None = None
        out_ready_term: str | None = None
        clear_term: str | None = None

        slot0_cone = next_cones.get(slots[0], set())
        for nid, meta in sorted(graph.nodes.items()):
            if str(meta["op"]) != "input":
                continue
            pname = nid.removeprefix("i_")
            pw = int(meta["width"])  # type: ignore[arg-type]
            if pw == elem_w and nid in slot0_cone and "data" in pname:
                in_data_term = nid
            elif pw == 1:
                low_p = pname.lower()
                if "clear" in low_p or "flush" in low_p or "rst" in low_p:
                    clear_term = nid
                elif "valid" in low_p or "push" in low_p or "enq" in low_p:
                    in_valid_term = nid
                elif "ready" in low_p or "pop" in low_p or "deq" in low_p:
                    out_ready_term = nid

        if in_data_term is None:
            for nid, meta in sorted(graph.nodes.items()):
                if (
                    str(meta["op"]) == "input"
                    and int(meta["width"]) == elem_w  # type: ignore[arg-type]
                    and nid in slot0_cone
                ):
                    in_data_term = nid
                    break

        # Detect whether ready/push allows simultaneous push+pop at count == N.
        full_sim = False
        if out_ready_term is not None:
            for out_k, out_t in graph.outputs.items():
                if "ready" in out_k.lower() and out_ready_term in _backward_cone(
                    graph, out_t
                ):
                    full_sim = True
                    break
            if not full_sim and count_state is not None:
                # Also check if slot_{N-1} can load in_data when count == N and pop == 1.
                last_cone = next_cones.get(slots[-1], set())
                if out_ready_term in last_cone and in_data_term in last_cone:
                    full_sim = True

        results.append(
            _R2Candidate(
                group_pattern=pat,
                slot_states=slots,
                valid_slot_states=companion_valids,
                count_state=count_state,
                n_slots=n_slots,
                elem_width=elem_w,
                in_data_term=in_data_term,
                in_valid_term=in_valid_term,
                out_ready_term=out_ready_term,
                clear_term=clear_term,
                supports_full_simultaneous_push_pop=full_sim,
                illegal_middle_read_span=illegal_span,
            )
        )
    return results


def _rewrite_r2_graph(
    graph: GfirStepGraph,
    cand: _R2Candidate,
    *,
    corrupt_pointer_wrap: bool = False,
) -> GfirStepGraph:
    assert cand.count_state is not None
    assert cand.in_data_term is not None
    assert cand.in_valid_term is not None
    assert cand.out_ready_term is not None

    nodes = copy.deepcopy(graph.nodes)
    tables = copy.deepcopy(graph.tables)
    init = dict(graph.init)
    next_map = dict(graph.next_map)
    outputs = dict(graph.outputs)

    n_slots = cand.n_slots
    elem_w = cand.elem_width
    idx_w = max(1, (n_slots - 1).bit_length())
    cnt_name = cand.count_state
    cnt_w = int(nodes[f"q_{cnt_name}"]["width"])  # type: ignore[arg-type]

    # Remove old shift slots (and any companion thermometer valid bits).
    for s in (*cand.slot_states, *cand.valid_slot_states):
        init.pop(s, None)
        next_map.pop(s, None)

    mem_name = "ring_mem"
    head_name = "ring_head"
    tail_name = "ring_tail"
    tables[mem_name] = {
        "size": n_slots,
        "index_width": idx_w,
        "element_width": elem_w,
        "init_bits": "x" * elem_w,
    }
    nodes[f"q_{mem_name}"] = {
        "op": "table_state",
        "width": elem_w,
        "args": [],
        "size": n_slots,
        "index_width": idx_w,
    }
    init[head_name] = "0" * idx_w
    init[tail_name] = "0" * idx_w
    nodes[f"q_{head_name}"] = {"op": "state", "width": idx_w, "args": []}
    nodes[f"q_{tail_name}"] = {"op": "state", "width": idx_w, "args": []}

    serial = (
        max(
            (int(k[1:]) for k in nodes if k.startswith("v") and k[1:].isdigit()),
            default=0,
        )
        + 1
    )

    def add_op(op: str, width: int, args: list[str], **attrs: object) -> str:
        nonlocal serial
        nid = f"v{serial}"
        serial += 1
        entry: dict[str, object] = {"op": op, "width": width, "args": args}
        entry.update(attrs)
        nodes[nid] = entry
        return nid

    def add_const(val: int, width: int) -> str:
        masked = val & ((1 << width) - 1)
        return add_op("const", width, [], bits=f"{masked:0{width}b}")

    q_cnt = f"q_{cnt_name}"
    q_head = f"q_{head_name}"
    q_tail = f"q_{tail_name}"
    q_mem = f"q_{mem_name}"

    zero_cnt = add_const(0, cnt_w)
    full_cnt = add_const(n_slots, cnt_w)
    one_cnt = add_const(1, cnt_w)
    zero_idx = add_const(0, idx_w)
    one_idx = add_const(1, idx_w)
    wrap_target = max(0, n_slots - 2) if corrupt_pointer_wrap else (n_slots - 1)
    last_idx = add_const(wrap_target, idx_w)
    zero_elem = add_const(0, elem_w)

    non_empty = add_op("ne", 1, [q_cnt, zero_cnt])
    not_full = add_op("ult", 1, [q_cnt, full_cnt])
    do_pop = add_op("and", 1, [non_empty, cand.out_ready_term])
    can_push = (
        add_op("or", 1, [not_full, do_pop])
        if cand.supports_full_simultaneous_push_pop
        else not_full
    )
    do_push = add_op("and", 1, [cand.in_valid_term, can_push])

    raw_head_read = add_op("table_read", elem_w, [q_mem, q_head])
    masked_head_data = add_op("select", elem_w, [non_empty, raw_head_read, zero_elem])

    # Replace every reference to old head slot q_{slot_0} with masked_head_data.
    old_head_q = f"q_{cand.slot_states[0]}"
    for meta in nodes.values():
        if "args" in meta:
            meta["args"] = [
                masked_head_data if str(a) == old_head_q else str(a)
                for a in meta["args"]  # type: ignore[union-attr]
            ]
    for out_k, out_t in list(outputs.items()):
        if out_t == old_head_q:
            outputs[out_k] = masked_head_data

    stored_mem = add_op(
        "table_store",
        elem_w,
        [q_mem, q_tail, cand.in_data_term],
        table=mem_name,
        size=n_slots,
    )
    step_mem = add_op("table_select", elem_w, [do_push, stored_mem, q_mem])

    head_end = add_op("eq", 1, [q_head, last_idx])
    head_plus = add_op("add", idx_w, [q_head, one_idx])
    head_inc = add_op("select", idx_w, [head_end, zero_idx, head_plus])
    step_head = add_op("select", idx_w, [do_pop, head_inc, q_head])

    tail_end = add_op("eq", 1, [q_tail, last_idx])
    tail_plus = add_op("add", idx_w, [q_tail, one_idx])
    tail_inc = add_op("select", idx_w, [tail_end, zero_idx, tail_plus])
    step_tail = add_op("select", idx_w, [do_push, tail_inc, q_tail])

    not_pop = add_op("not", 1, [do_pop])
    not_push = add_op("not", 1, [do_push])
    push_only = add_op("and", 1, [do_push, not_pop])
    pop_only = add_op("and", 1, [not_push, do_pop])
    cnt_plus = add_op("add", cnt_w, [q_cnt, one_cnt])
    cnt_minus = add_op("sub", cnt_w, [q_cnt, one_cnt])
    cnt_after_pop = add_op("select", cnt_w, [pop_only, cnt_minus, q_cnt])
    step_cnt = add_op("select", cnt_w, [push_only, cnt_plus, cnt_after_pop])

    if cand.clear_term is not None:
        next_map[mem_name] = add_op(
            "table_select", elem_w, [cand.clear_term, q_mem, step_mem]
        )
        next_map[head_name] = add_op(
            "select", idx_w, [cand.clear_term, zero_idx, step_head]
        )
        next_map[tail_name] = add_op(
            "select", idx_w, [cand.clear_term, zero_idx, step_tail]
        )
        next_map[cnt_name] = add_op(
            "select", cnt_w, [cand.clear_term, zero_cnt, step_cnt]
        )
    else:
        next_map[mem_name] = step_mem
        next_map[head_name] = step_head
        next_map[tail_name] = step_tail
        next_map[cnt_name] = step_cnt

    return _rebuild_graph(
        nodes=nodes,
        tables=tables,
        init=init,
        next_map=next_map,
        outputs=outputs,
        spans=graph.source_spans,
        contracts=graph.contracts,
        four_state=True,
        bit_slice_symmetric_inputs=graph.bit_slice_symmetric_inputs,
    )


def _verify_r2_use_site(
    old_graph: GfirStepGraph,
    cand: _R2Candidate,
    new_graph_fn: Callable[[], GfirStepGraph],
) -> tuple[
    bool,
    str,
    GfirStepGraph | None,
    tuple[RewriteObligationResult, ...],
    SourceSpanRecord | None,
]:
    obs: list[RewriteObligationResult] = []
    t0 = time.perf_counter()

    if cand.illegal_middle_read_span is not None:
        obs.append(
            RewriteObligationResult(
                stage="stage1_structural",
                name="fifo_head_read_only",
                status="FAILED",
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                detail=f"non-head shift slot in {cand.group_pattern!r} feeds non-shift consumer",
            )
        )
        return (
            False,
            "STRUCTURAL_PRECONDITION_FAILED",
            None,
            tuple(obs),
            cand.illegal_middle_read_span,
        )

    obs.append(
        RewriteObligationResult(
            stage="stage1_structural",
            name="fifo_head_read_only",
            status="PROVED",
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        )
    )

    if (
        cand.count_state is None
        or cand.in_data_term is None
        or cand.in_valid_term is None
        or cand.out_ready_term is None
    ):
        obs.append(
            RewriteObligationResult(
                stage="stage1_structural",
                name="single_push_pop_port",
                status="FAILED",
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                detail="missing counted single-push/single-pop FIFO control ports",
            )
        )
        return False, "STRUCTURAL_PRECONDITION_FAILED", None, tuple(obs), None

    obs.append(
        RewriteObligationResult(
            stage="stage1_structural",
            name="single_push_pop_port",
            status="PROVED",
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        )
    )

    z3 = _load_z3()
    enc_old = old_graph.build_z3_step(
        four_state=True,
        bit_slice_width=2,
        state_symbol_prefix="old_",
    )
    cnt_name = cand.count_state
    n_slots = cand.n_slots
    first_slot_fs: FourStateVec = enc_old.states[cand.slot_states[0]]  # type: ignore[assignment]
    elem_w = first_slot_fs.width

    old_cnt: FourStateVec = enc_old.states[cnt_name]  # type: ignore[assignment]
    old_next_cnt: FourStateVec = enc_old.next_states[cnt_name]  # type: ignore[assignment]
    cnt_w = old_cnt.width

    # Known control inputs; in_data may carry arbitrary 4-state X/Z payload bits!
    in_data_port = cand.in_data_term.removeprefix("i_")
    known_ctrl_inputs = [
        _fs_is_known(z3, fs_in)  # type: ignore[arg-type]
        for p, fs_in in enc_old.inputs.items()
        if p != in_data_port
    ]

    # Single-circuit precondition on old_graph:
    # 1. count is known and <= N
    # 2. empty slots (i >= count) hold 0 (vacated slots cleared on pop/init/clear)
    zero_slot = FourStateVec(
        width=elem_w,
        value=z3.BitVecVal(0, elem_w),
        known=z3.BitVecVal((1 << elem_w) - 1, elem_w),
        z=z3.BitVecVal(0, elem_w),
    )

    def pre_old(c_vec: FourStateVec, slot_lookup: Mapping[str, FourStateVec]) -> object:
        clauses: list[object] = [
            _fs_is_known(z3, c_vec),
            z3.ULE(c_vec.value, z3.BitVecVal(n_slots, cnt_w)),
        ]
        for i, sname in enumerate(cand.slot_states):
            clauses.append(
                z3.Implies(
                    z3.UGE(z3.BitVecVal(i, cnt_w), c_vec.value),
                    _fs_case_eq(z3, slot_lookup[sname], zero_slot),
                )
            )
        return z3.And(*clauses)

    pre_s_old = pre_old(old_cnt, enc_old.states)  # type: ignore[arg-type]
    pre_next_old = pre_old(old_next_cnt, enc_old.next_states)  # type: ignore[arg-type]

    stage2_syms: dict[str, FourStateVec] = {
        f"old.{cnt_name}": old_cnt,
        f"old.next_{cnt_name}": old_next_cnt,
        **{f"in.{k}": v for k, v in enc_old.inputs.items()},  # type: ignore[misc]
    }

    non_vac = _check_non_vacuity(
        z3,
        name="fifo_precondition_non_vacuous_at_full",
        assumptions=[
            *enc_old.well_formed,
            *known_ctrl_inputs,
            pre_s_old,
            old_cnt.value == z3.BitVecVal(n_slots, cnt_w),
        ],
    )
    obs.append(non_vac)
    if non_vac.status != "PROVED":
        return False, "SEMANTIC_PRECONDITION_FAILED", None, tuple(obs), None

    # Stage 2 inductive check: catches unguarded overflow on push or underflow on pop!
    pre_ind_ob = _prove_z3(
        z3,
        stage="stage2_semantic",
        name="no_overflow_or_underflow_precondition_inductive",
        assumptions=[*enc_old.well_formed, *known_ctrl_inputs, pre_s_old],
        claim=pre_next_old,
        model_symbols=stage2_syms,
    )
    obs.append(pre_ind_ob)
    if pre_ind_ob.status != "PROVED":
        cnt_span = old_graph.source_spans.get(old_graph.next_map[cnt_name])
        return False, "SEMANTIC_PRECONDITION_FAILED", None, tuple(obs), cnt_span

    # Build post-rewrite graph and run Stage 3 4-state ShiftRingRel miter!
    new_graph = new_graph_fn()
    enc_new = new_graph.build_z3_step(
        four_state=True,
        bit_slice_width=2,
        state_symbol_prefix="new_",
    )

    new_cnt: FourStateVec = enc_new.states[cnt_name]  # type: ignore[assignment]
    new_head: FourStateVec = enc_new.states["ring_head"]  # type: ignore[assignment]
    new_tail: FourStateVec = enc_new.states["ring_tail"]  # type: ignore[assignment]
    new_mem: FourStateTableVec = enc_new.tables["ring_mem"]  # type: ignore[assignment]

    new_next_cnt: FourStateVec = enc_new.next_states[cnt_name]  # type: ignore[assignment]
    new_next_head: FourStateVec = enc_new.next_states["ring_head"]  # type: ignore[assignment]
    new_next_tail: FourStateVec = enc_new.next_states["ring_tail"]  # type: ignore[assignment]
    new_next_mem: FourStateTableVec = enc_new.next_tables["ring_mem"]  # type: ignore[assignment]

    idx_w = new_head.width
    wide_w = max(cnt_w, idx_w) + 2
    n_bv = z3.BitVecVal(n_slots, wide_w)
    sk_i = z3.BitVec("sk_r2_post_i", wide_w)
    sk_i_in_b = z3.ULT(sk_i, n_bv)

    def select_old_slot(
        slots_o: Mapping[str, FourStateVec], log_idx_wide: object
    ) -> FourStateVec:
        first_s = slots_o[cand.slot_states[0]]
        acc_v = first_s.value
        acc_k = first_s.known
        acc_z = first_s.z & ~first_s.known  # type: ignore[operator]
        for i in range(1, n_slots):
            same_i = log_idx_wide == z3.BitVecVal(i, wide_w)
            si = slots_o[cand.slot_states[i]]
            acc_v = z3.If(same_i, si.value, acc_v)
            acc_k = z3.If(same_i, si.known, acc_k)
            acc_z = z3.If(same_i, si.z & ~si.known, acc_z)  # type: ignore[operator]
        return FourStateVec(width=elem_w, value=acc_v, known=acc_k, z=acc_z)

    def ring_pointer_inv(
        c_o: FourStateVec,
        c_n: FourStateVec,
        h_n: FourStateVec,
        t_n: FourStateVec,
    ) -> object:
        h_ext = z3.ZeroExt(wide_w - idx_w, h_n.value)
        t_ext = z3.ZeroExt(wide_w - idx_w, t_n.value)
        c_ext = z3.ZeroExt(wide_w - cnt_w, c_n.value)
        sum_hc = h_ext + c_ext
        mod_hc = z3.If(z3.UGE(sum_hc, n_bv), sum_hc - n_bv, sum_hc)
        return z3.And(
            _fs_is_known(z3, c_o),
            _fs_is_known(z3, c_n),
            _fs_is_known(z3, h_n),
            _fs_is_known(z3, t_n),
            c_o.value == c_n.value,
            z3.ULE(c_ext, n_bv),
            z3.ULT(h_ext, n_bv),
            t_ext == mod_hc,
        )

    def slot_rel_at(
        slots_o: Mapping[str, FourStateVec],
        c_n: FourStateVec,
        h_n: FourStateVec,
        m_n: FourStateTableVec,
        log_idx_wide: object,
    ) -> object:
        h_ext = z3.ZeroExt(wide_w - idx_w, h_n.value)
        c_ext = z3.ZeroExt(wide_w - cnt_w, c_n.value)
        sum_hi = h_ext + log_idx_wide  # type: ignore[operator]
        phys_ext = z3.If(z3.UGE(sum_hi, n_bv), sum_hi - n_bv, sum_hi)
        phys_idx = z3.Extract(idx_w - 1, 0, phys_ext)
        ring_elem = _fs_table_slot(z3, m_n, phys_idx)
        old_elem = select_old_slot(slots_o, log_idx_wide)
        return z3.Implies(
            z3.ULT(log_idx_wide, c_ext),
            _fs_case_eq(z3, old_elem, ring_elem),
        )

    zero_wide = z3.BitVecVal(0, wide_w)
    sk_plus_1 = sk_i + z3.BitVecVal(1, wide_w)
    rel_pre = z3.And(
        ring_pointer_inv(old_cnt, new_cnt, new_head, new_tail),
        slot_rel_at(enc_old.states, new_cnt, new_head, new_mem, zero_wide),  # type: ignore[arg-type]
        slot_rel_at(enc_old.states, new_cnt, new_head, new_mem, sk_i),  # type: ignore[arg-type]
        slot_rel_at(enc_old.states, new_cnt, new_head, new_mem, sk_plus_1),  # type: ignore[arg-type]
    )
    rel_post_skolem = z3.And(
        ring_pointer_inv(old_next_cnt, new_next_cnt, new_next_head, new_next_tail),
        slot_rel_at(
            enc_old.next_states,  # type: ignore[arg-type]
            new_next_cnt,
            new_next_head,
            new_next_mem,
            sk_i,
        ),
    )

    miter_syms: dict[str, FourStateVec] = {
        **stage2_syms,
        "new.ring_head": new_head,
        "new.ring_tail": new_tail,
        f"new.{cnt_name}": new_cnt,
        "new.next_ring_head": new_next_head,
        "new.next_ring_tail": new_next_tail,
    }

    # Stage 3a: Init establishes ShiftRingRel with uninitialized 4-state X ring_mem!
    init_assumptions: list[object] = [
        *enc_old.well_formed,
        *enc_new.well_formed,
        sk_i_in_b,
    ]
    for st, bits in old_graph.init.items():
        init_assumptions.append(_fs_equals_pattern(z3, enc_old.states[st], bits))  # type: ignore[arg-type]
    for st, bits in new_graph.init.items():
        init_assumptions.append(_fs_equals_pattern(z3, enc_new.states[st], bits))  # type: ignore[arg-type]
    # Notice enc_new.tables["ring_mem"] is deliberately UNCONSTRAINED 4-state X/Z!

    init_claim = z3.And(
        pre_s_old,
        ring_pointer_inv(old_cnt, new_cnt, new_head, new_tail),
        slot_rel_at(enc_old.states, new_cnt, new_head, new_mem, sk_i),  # type: ignore[arg-type]
    )
    init_ob = _prove_z3(
        z3,
        stage="stage3_miter",
        name="init_establishes_shift_ring_relation",
        assumptions=init_assumptions,
        claim=init_claim,
        model_symbols=miter_syms,
    )
    obs.append(init_ob)
    if init_ob.status != "PROVED":
        return False, "TRANSLATION_VALIDATION_FAILED", None, tuple(obs), None

    # Stage 3b: Non-vacuity + 1-step inductive preservation of ShiftRingRel.
    miter_assumptions = [
        *enc_old.well_formed,
        *enc_new.well_formed,
        *known_ctrl_inputs,
        sk_i_in_b,
        pre_s_old,
        rel_pre,
    ]
    rel_non_vac = _check_non_vacuity(
        z3,
        name="shift_ring_relation_non_vacuous",
        assumptions=[
            *miter_assumptions,
            old_cnt.value == z3.BitVecVal(n_slots, cnt_w),
        ],
    )
    obs.append(rel_non_vac)
    if rel_non_vac.status != "PROVED":
        return False, "TRANSLATION_VALIDATION_FAILED", None, tuple(obs), None

    step_ob = _prove_z3(
        z3,
        stage="stage3_miter",
        name="step_preserves_shift_ring_relation",
        assumptions=miter_assumptions,
        claim=rel_post_skolem,
        model_symbols=miter_syms,
    )
    obs.append(step_ob)
    if step_ob.status != "PROVED":
        return False, "TRANSLATION_VALIDATION_FAILED", None, tuple(obs), None

    # Stage 3c: All outputs 4-state case_eq + ready non-degrading.
    out_claims: list[object] = []
    for out_k in sorted(old_graph.outputs):
        o_old: FourStateVec = enc_old.outputs[out_k]  # type: ignore[assignment]
        o_new: FourStateVec = enc_new.outputs[out_k]  # type: ignore[assignment]
        out_claims.append(_fs_case_eq(z3, o_old, o_new))
        if "ready" in out_k.lower() and o_old.width == 1:
            one1 = z3.BitVecVal(1, 1)
            out_claims.append(
                z3.Implies(
                    z3.And(_fs_is_known(z3, o_old), o_old.value == one1),
                    z3.And(_fs_is_known(z3, o_new), o_new.value == one1),
                )
            )
    out_ob = _prove_z3(
        z3,
        stage="stage3_miter",
        name="outputs_four_state_case_eq_and_ready_non_degrading",
        assumptions=miter_assumptions,
        claim=z3.And(*out_claims) if out_claims else z3.BoolVal(True),
        model_symbols=miter_syms,
    )
    obs.append(out_ob)
    if out_ob.status != "PROVED":
        return False, "TRANSLATION_VALIDATION_FAILED", None, tuple(obs), None

    return True, "OK", new_graph, tuple(obs), None


# ---------------------------------------------------------------------------
# Public Stateful Rewrite Driver
# ---------------------------------------------------------------------------


def apply_verified_stateful_rewrites(
    graph: GfirStepGraph,
    *,
    subject: str = "module",
    optimization_goal: OptimizationGoal = "balanced",
    ignore_cost_model: bool = False,
    receipt_lock_path: str | Path | None = None,
    rule_pack_path: str | Path | None = None,
    enabled_rules: Sequence[str] | None = None,
    _inject_r2_wrap_bug: bool = False,
) -> StatefulRewriteSessionResult:
    """Match, cost-filter, rewrite, and formally verify stateful rules on ``graph``."""

    t_session = time.perf_counter()
    manifest = load_rule_pack(rule_pack_path)
    lock_store = (
        ReceiptLockStore.load(receipt_lock_path)
        if receipt_lock_path is not None
        else ReceiptLockStore()
    )
    eff_policy, forbid_span, forbid_detail = _effective_rewrite_policy(graph)
    rule_filter = set(enabled_rules) if enabled_rules is not None else None

    curr_graph = graph
    entries: list[StatefulRewriteAuditEntry] = []

    # 1. Rule R4: mask_isolated_unreset_table
    if "mask_isolated_unreset_table" in manifest.rules and (
        rule_filter is None or "mask_isolated_unreset_table" in rule_filter
    ):
        r4_spec = manifest.rules["mask_isolated_unreset_table"]
        r4_theorem = str(r4_spec["lean_theorem"])
        r4_cost = r4_spec["cost_model"]  # type: ignore[index]
        min_n = int(
            r4_cost["min_depth_fmax" if optimization_goal == "fmax" else "min_depth_balanced"]  # type: ignore[index]
        )
        min_bits = int(r4_cost.get("min_table_bits_balanced", 64))  # type: ignore[union-attr]

        for cand in _discover_r4_candidates(curr_graph):
            t_cand = time.perf_counter()
            params = {"N": cand.n_rows, "W": cand.elem_width}
            trans_digests: dict[str, str] = {
                f"state:{cand.table_name}": curr_graph.transitive_digest_for(
                    f"state:{cand.table_name}"
                )
            }
            if cand.mask_state is not None:
                trans_digests[f"state:{cand.mask_state}"] = (
                    curr_graph.transitive_digest_for(f"state:{cand.mask_state}")
                )
            for out_k in sorted(curr_graph.outputs):
                trans_digests[f"output:{out_k}"] = curr_graph.transitive_digest_for(
                    f"output:{out_k}"
                )
            cache_key = _compute_cache_key(
                rule_id="mask_isolated_unreset_table",
                rule_pack_sha256=manifest.sha256,
                params=params,
                rewrite_policy=eff_policy,
                optimization_goal=optimization_goal,
                transitive_digests=trans_digests,
            )

            if eff_policy == "forbid":
                entries.append(
                    StatefulRewriteAuditEntry(
                        rule_id="mask_isolated_unreset_table",
                        lean_theorem=r4_theorem,
                        target_region=cand.table_name,
                        parameters=params,
                        status="REJECTED_CONTRACT",
                        reason_code="REWRITE_FORBIDDEN_BY_CONTRACT",
                        rewrite_policy=eff_policy,
                        optimization_goal=optimization_goal,
                        cache_key=cache_key,
                        cache_hit=False,
                        elapsed_ms=(time.perf_counter() - t_cand) * 1000.0,
                        old_subgraph_digest=curr_graph.subgraph_digest,
                        new_subgraph_digest=None,
                        transitive_cone_digests=trans_digests,
                        offending_span=forbid_span,
                        notes=f"blocked by contract on {forbid_detail}",
                    )
                )
                continue

            if not ignore_cost_model and (
                cand.n_rows < min_n or cand.n_rows * cand.elem_width < min_bits
            ):
                entries.append(
                    StatefulRewriteAuditEntry(
                        rule_id="mask_isolated_unreset_table",
                        lean_theorem=r4_theorem,
                        target_region=cand.table_name,
                        parameters=params,
                        status="REJECTED_COST_MODEL",
                        reason_code="COST_MODEL_UNPROFITABLE",
                        rewrite_policy=eff_policy,
                        optimization_goal=optimization_goal,
                        cache_key=cache_key,
                        cache_hit=False,
                        elapsed_ms=(time.perf_counter() - t_cand) * 1000.0,
                        old_subgraph_digest=curr_graph.subgraph_digest,
                        new_subgraph_digest=None,
                        transitive_cone_digests=trans_digests,
                        notes=f"requires N>={min_n}, N*W>={min_bits} under {optimization_goal}",
                    )
                )
                continue

            cached = lock_store.lookup(
                cache_key=cache_key,
                rule_pack_sha256=manifest.sha256,
                transitive_digests=trans_digests,
            )
            if cached is not None:
                rewritten = _rewrite_r4_graph(curr_graph, cand)
                entries.append(
                    StatefulRewriteAuditEntry(
                        rule_id="mask_isolated_unreset_table",
                        lean_theorem=r4_theorem,
                        target_region=cand.table_name,
                        parameters=params,
                        status="VERIFIED_CACHED",
                        reason_code="RECEIPT_LOCK_HIT",
                        rewrite_policy=eff_policy,
                        optimization_goal=optimization_goal,
                        cache_key=cache_key,
                        cache_hit=True,
                        elapsed_ms=(time.perf_counter() - t_cand) * 1000.0,
                        old_subgraph_digest=curr_graph.subgraph_digest,
                        new_subgraph_digest=rewritten.subgraph_digest,
                        transitive_cone_digests=trans_digests,
                    )
                )
                curr_graph = rewritten
                continue

            rewritten = _rewrite_r4_graph(curr_graph, cand)
            ok, reason, obs, bad_span = _verify_r4_use_site(curr_graph, rewritten, cand)
            elapsed = (time.perf_counter() - t_cand) * 1000.0
            if ok:
                entry = StatefulRewriteAuditEntry(
                    rule_id="mask_isolated_unreset_table",
                    lean_theorem=r4_theorem,
                    target_region=cand.table_name,
                    parameters=params,
                    status="VERIFIED_APPLIED",
                    reason_code="OK",
                    rewrite_policy=eff_policy,
                    optimization_goal=optimization_goal,
                    cache_key=cache_key,
                    cache_hit=False,
                    elapsed_ms=elapsed,
                    old_subgraph_digest=curr_graph.subgraph_digest,
                    new_subgraph_digest=rewritten.subgraph_digest,
                    transitive_cone_digests=trans_digests,
                    obligations=obs,
                )
                entries.append(entry)
                lock_store.record(entry, rule_pack_sha256=manifest.sha256)
                curr_graph = rewritten
            else:
                rej_status: Literal["REJECTED_PRECONDITION", "REJECTED_MITER"] = (
                    "REJECTED_MITER"
                    if reason == "TRANSLATION_VALIDATION_FAILED"
                    else "REJECTED_PRECONDITION"
                )
                entries.append(
                    StatefulRewriteAuditEntry(
                        rule_id="mask_isolated_unreset_table",
                        lean_theorem=r4_theorem,
                        target_region=cand.table_name,
                        parameters=params,
                        status=rej_status,
                        reason_code=reason,
                        rewrite_policy=eff_policy,
                        optimization_goal=optimization_goal,
                        cache_key=cache_key,
                        cache_hit=False,
                        elapsed_ms=elapsed,
                        old_subgraph_digest=curr_graph.subgraph_digest,
                        new_subgraph_digest=None,
                        transitive_cone_digests=trans_digests,
                        obligations=obs,
                        offending_span=bad_span,
                    )
                )

    # 2. Rule R2: shift_to_ring_fifo
    if "shift_to_ring_fifo" in manifest.rules and (
        rule_filter is None or "shift_to_ring_fifo" in rule_filter
    ):
        r2_spec = manifest.rules["shift_to_ring_fifo"]
        r2_theorem = str(r2_spec["lean_theorem"])
        r2_cost = r2_spec["cost_model"]  # type: ignore[index]
        min_n = int(
            r2_cost["min_depth_fmax" if optimization_goal == "fmax" else "min_depth_balanced"]  # type: ignore[index]
        )
        min_w = int(r2_cost["min_payload_width"])  # type: ignore[index]

        for cand in _discover_r2_candidates(curr_graph):
            t_cand = time.perf_counter()
            params = {"N": cand.n_slots, "W": cand.elem_width}
            trans_digests = {
                f"state:{s}": curr_graph.transitive_digest_for(f"state:{s}")
                for s in cand.slot_states
            }
            if cand.count_state is not None:
                trans_digests[f"state:{cand.count_state}"] = (
                    curr_graph.transitive_digest_for(f"state:{cand.count_state}")
                )
            for out_k in sorted(curr_graph.outputs):
                trans_digests[f"output:{out_k}"] = curr_graph.transitive_digest_for(
                    f"output:{out_k}"
                )
            cache_key = _compute_cache_key(
                rule_id="shift_to_ring_fifo",
                rule_pack_sha256=manifest.sha256,
                params=params,
                rewrite_policy=eff_policy,
                optimization_goal=optimization_goal,
                transitive_digests=trans_digests,
            )

            if eff_policy == "forbid":
                entries.append(
                    StatefulRewriteAuditEntry(
                        rule_id="shift_to_ring_fifo",
                        lean_theorem=r2_theorem,
                        target_region=cand.group_pattern,
                        parameters=params,
                        status="REJECTED_CONTRACT",
                        reason_code="REWRITE_FORBIDDEN_BY_CONTRACT",
                        rewrite_policy=eff_policy,
                        optimization_goal=optimization_goal,
                        cache_key=cache_key,
                        cache_hit=False,
                        elapsed_ms=(time.perf_counter() - t_cand) * 1000.0,
                        old_subgraph_digest=curr_graph.subgraph_digest,
                        new_subgraph_digest=None,
                        transitive_cone_digests=trans_digests,
                        offending_span=forbid_span,
                        notes=f"blocked by contract on {forbid_detail}",
                    )
                )
                continue

            # Always check Stage 1 structural preconditions BEFORE cost-model rejection
            # so illegal non-FIFO shift chains (e.g. IssueQueue2Picker) report exact
            # structural violations rather than masking them under N < min_n.
            if cand.illegal_middle_read_span is not None:
                _, reason, _, obs, bad_span = _verify_r2_use_site(
                    curr_graph,
                    cand,
                    lambda c=cand, g=curr_graph: _rewrite_r2_graph(g, c),
                )
                entries.append(
                    StatefulRewriteAuditEntry(
                        rule_id="shift_to_ring_fifo",
                        lean_theorem=r2_theorem,
                        target_region=cand.group_pattern,
                        parameters=params,
                        status="REJECTED_PRECONDITION",
                        reason_code=reason,
                        rewrite_policy=eff_policy,
                        optimization_goal=optimization_goal,
                        cache_key=cache_key,
                        cache_hit=False,
                        elapsed_ms=(time.perf_counter() - t_cand) * 1000.0,
                        old_subgraph_digest=curr_graph.subgraph_digest,
                        new_subgraph_digest=None,
                        transitive_cone_digests=trans_digests,
                        obligations=obs,
                        offending_span=bad_span,
                    )
                )
                continue

            if not ignore_cost_model and (
                cand.n_slots < min_n or cand.elem_width < min_w
            ):
                entries.append(
                    StatefulRewriteAuditEntry(
                        rule_id="shift_to_ring_fifo",
                        lean_theorem=r2_theorem,
                        target_region=cand.group_pattern,
                        parameters=params,
                        status="REJECTED_COST_MODEL",
                        reason_code="COST_MODEL_UNPROFITABLE",
                        rewrite_policy=eff_policy,
                        optimization_goal=optimization_goal,
                        cache_key=cache_key,
                        cache_hit=False,
                        elapsed_ms=(time.perf_counter() - t_cand) * 1000.0,
                        old_subgraph_digest=curr_graph.subgraph_digest,
                        new_subgraph_digest=None,
                        transitive_cone_digests=trans_digests,
                        notes=f"ASAP7 7nm gate requires N>={min_n}, W>={min_w} under {optimization_goal}",
                    )
                )
                continue

            if not _inject_r2_wrap_bug:
                cached = lock_store.lookup(
                    cache_key=cache_key,
                    rule_pack_sha256=manifest.sha256,
                    transitive_digests=trans_digests,
                )
                if cached is not None:
                    rewritten = _rewrite_r2_graph(curr_graph, cand)
                    entries.append(
                        StatefulRewriteAuditEntry(
                            rule_id="shift_to_ring_fifo",
                            lean_theorem=r2_theorem,
                            target_region=cand.group_pattern,
                            parameters=params,
                            status="VERIFIED_CACHED",
                            reason_code="RECEIPT_LOCK_HIT",
                            rewrite_policy=eff_policy,
                            optimization_goal=optimization_goal,
                            cache_key=cache_key,
                            cache_hit=True,
                            elapsed_ms=(time.perf_counter() - t_cand) * 1000.0,
                            old_subgraph_digest=curr_graph.subgraph_digest,
                            new_subgraph_digest=rewritten.subgraph_digest,
                            transitive_cone_digests=trans_digests,
                        )
                    )
                    curr_graph = rewritten
                    continue

            ok, reason, rewritten_opt, obs, bad_span = _verify_r2_use_site(
                curr_graph,
                cand,
                lambda c=cand, g=curr_graph: _rewrite_r2_graph(
                    g, c, corrupt_pointer_wrap=_inject_r2_wrap_bug
                ),
            )
            elapsed = (time.perf_counter() - t_cand) * 1000.0
            if ok and rewritten_opt is not None:
                entry = StatefulRewriteAuditEntry(
                    rule_id="shift_to_ring_fifo",
                    lean_theorem=r2_theorem,
                    target_region=cand.group_pattern,
                    parameters=params,
                    status="VERIFIED_APPLIED",
                    reason_code="OK",
                    rewrite_policy=eff_policy,
                    optimization_goal=optimization_goal,
                    cache_key=cache_key,
                    cache_hit=False,
                    elapsed_ms=elapsed,
                    old_subgraph_digest=curr_graph.subgraph_digest,
                    new_subgraph_digest=rewritten_opt.subgraph_digest,
                    transitive_cone_digests=trans_digests,
                    obligations=obs,
                )
                entries.append(entry)
                lock_store.record(entry, rule_pack_sha256=manifest.sha256)
                curr_graph = rewritten_opt
            else:
                rej_status = (
                    "REJECTED_MITER"
                    if reason == "TRANSLATION_VALIDATION_FAILED"
                    else "REJECTED_PRECONDITION"
                )
                entries.append(
                    StatefulRewriteAuditEntry(
                        rule_id="shift_to_ring_fifo",
                        lean_theorem=r2_theorem,
                        target_region=cand.group_pattern,
                        parameters=params,
                        status=rej_status,
                        reason_code=reason,
                        rewrite_policy=eff_policy,
                        optimization_goal=optimization_goal,
                        cache_key=cache_key,
                        cache_hit=False,
                        elapsed_ms=elapsed,
                        old_subgraph_digest=curr_graph.subgraph_digest,
                        new_subgraph_digest=None,
                        transitive_cone_digests=trans_digests,
                        obligations=obs,
                        offending_span=bad_span,
                    )
                )

    if receipt_lock_path is not None:
        lock_store.save(receipt_lock_path)

    return StatefulRewriteSessionResult(
        subject=subject,
        rule_pack_sha256=manifest.sha256,
        effective_rewrite_policy=eff_policy,
        optimization_goal=optimization_goal,
        initial_graph=graph,
        final_graph=curr_graph,
        entries=tuple(entries),
        total_elapsed_ms=(time.perf_counter() - t_session) * 1000.0,
    )
