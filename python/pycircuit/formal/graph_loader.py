"""Load compiled GFIR step graphs or captured @ac.module ASTs directly into Z3."""

from __future__ import annotations

import ast
import hashlib
import json
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from types import ModuleType
from typing import Any

from .._native_verify import export_gfir_smt
from .._source_capture import _capture_source_file, _CapturedSourceFile
from .contracts import (
    ContractObligation,
    ContractProofReceipt,
    _check_obligation,
    _load_z3,
)
from .thermometer import (
    FourStateVec,
    _fs_and,
    _fs_not,
    _fs_or,
    _fs_select,
    _fs_sym,
)


def _sha256_hex(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class SourceSpanRecord:
    """One-based source provenance attached to an SSA step-graph node."""

    path: str
    line: int
    column: int
    end_line: int
    end_column: int

    def to_dict(self) -> dict[str, object]:
        return {
            "path": self.path,
            "line": self.line,
            "column": self.column,
            "end_line": self.end_line,
            "end_column": self.end_column,
        }


@dataclass(frozen=True)
class FourStateTableVec:
    """Three-plane four-state Z3 Table with eager read-over-write Kleene AST."""

    size: int
    index_width: int
    element_width: int
    value: object
    known: object
    z: object
    kind: str = "leaf"
    const_elem: FourStateVec | None = None
    store_op: tuple[FourStateTableVec, FourStateVec, FourStateVec] | None = None
    select_op: tuple[FourStateVec, FourStateTableVec, FourStateTableVec] | None = None

    def read_known_inbounds(self, z3: ModuleType, norm_idx_bv: object) -> FourStateVec:
        """Evaluate 4-state slot at in-bounds `index_width`-bit `norm_idx_bv` without `Store`/`K`."""

        if self.kind == "const":
            assert self.const_elem is not None
            return self.const_elem
        if self.kind == "store":
            assert self.store_op is not None
            base, st_idx, st_val = self.store_op
            idx_ones = z3.BitVecVal((1 << st_idx.width) - 1, st_idx.width)
            st_idx_known = st_idx.known == idx_ones
            cmp_w = max(st_idx.width, self.index_width + 1)
            st_in_b = z3.ULT(
                _resize_bv(z3, st_idx.value, cmp_w),
                z3.BitVecVal(self.size, cmp_w),
            )
            st_norm = _resize_bv(z3, st_idx.value, self.index_width)
            hit = z3.And(st_in_b, norm_idx_bv == st_norm)
            base_elem = base.read_known_inbounds(z3, norm_idx_bv)
            clean_z = st_val.z & ~st_val.known  # type: ignore[operator]
            zeros_e = z3.BitVecVal(0, self.element_width)
            return FourStateVec(
                width=self.element_width,
                value=z3.If(
                    st_idx_known,
                    z3.If(hit, st_val.value, base_elem.value),
                    zeros_e,
                ),
                known=z3.If(
                    st_idx_known,
                    z3.If(hit, st_val.known, base_elem.known),
                    zeros_e,
                ),
                z=z3.If(
                    st_idx_known,
                    z3.If(hit, clean_z, base_elem.z),
                    zeros_e,
                ),
            )
        if self.kind == "select":
            assert self.select_op is not None
            cond_fs, t_tbl, f_tbl = self.select_op
            return _fs_select(
                z3,
                cond_fs,
                t_tbl.read_known_inbounds(z3, norm_idx_bv),
                f_tbl.read_known_inbounds(z3, norm_idx_bv),
            )
        raw_k = z3.Select(self.known, norm_idx_bv)
        return FourStateVec(
            width=self.element_width,
            value=z3.Select(self.value, norm_idx_bv),
            known=raw_k,
            z=z3.Select(self.z, norm_idx_bv) & ~raw_k,
        )


@dataclass(frozen=True)
class Z3StepEncoding:
    """Compiled Z3 symbolic transition step derived from a ``GfirStepGraph``."""

    four_state: bool
    inputs: dict[str, object]
    states: dict[str, object]
    tables: dict[str, object]
    next_states: dict[str, object]
    next_tables: dict[str, object]
    outputs: dict[str, object]
    well_formed: tuple[object, ...]
    terms: dict[str, object]


def _compute_transitive_cone_digests(
    *,
    nodes: Mapping[str, Mapping[str, object]],
    tables: Mapping[str, Mapping[str, object]],
    init: Mapping[str, str],
    next_map: Mapping[str, str],
    outputs: Mapping[str, str],
    cone_digests: Mapping[str, str],
    four_state: bool,
) -> dict[str, str]:
    """Compute cross-cycle state-closure Merkle digests for every state and output."""

    committed_to_state = {
        f"q_{st}": st for st in set(init) | set(tables) | set(next_map)
    }

    def closure_for_root(key: str, root_term: str) -> str:
        visited: set[str] = set()
        closure_states: set[str] = set()
        stack = [root_term]
        while stack:
            curr = stack.pop()
            if curr in visited:
                continue
            visited.add(curr)
            st = committed_to_state.get(curr)
            if st is not None:
                closure_states.add(st)
                nxt = next_map.get(st)
                if nxt is not None:
                    stack.append(nxt)
            nmeta = nodes.get(curr)
            if isinstance(nmeta, Mapping):
                raw_args = nmeta.get("args", [])
                if isinstance(raw_args, list):
                    for arg in raw_args:
                        if isinstance(arg, str):
                            stack.append(arg)
        mode = "tmode:4state|" if four_state else "tmode:2state|"
        root_d = cone_digests.get(key, _sha256_hex(root_term))
        parts = [f"{mode}{key}={root_d}"]
        for st in sorted(closure_states):
            if st in tables:
                tmeta = tables[st]
                init_tag = (
                    f"tbl:{tmeta.get('size')}:{tmeta.get('element_width')}:"
                    f"{tmeta.get('init_bits', '')}"
                )
            else:
                init_tag = f"reg:{init.get(st, '')}"
            st_cone = cone_digests.get(f"state:{st}", "")
            parts.append(f"dep:{st}:{init_tag}:{st_cone}")
        return _sha256_hex("|".join(parts))

    out: dict[str, str] = {}
    for st, nxt in sorted(next_map.items()):
        out[f"state:{st}"] = closure_for_root(f"state:{st}", nxt)
    for ok, ot in sorted(outputs.items()):
        out[f"output:{ok}"] = closure_for_root(f"output:{ok}", ot)
    return out


@dataclass(frozen=True)
class GfirStepGraph:
    """Canonical structured transition graph shared by C++ gfir-smt and Python capture."""

    nodes: dict[str, dict[str, object]]
    tables: dict[str, dict[str, object]]
    fifos: tuple[dict[str, object], ...]
    init: dict[str, str]
    next_map: dict[str, str]
    outputs: dict[str, str]
    order: tuple[str, ...]
    state_groups: dict[str, tuple[str, ...]]
    payload_only_inputs: tuple[str, ...]
    bit_slice_symmetric_inputs: tuple[str, ...]
    subgraph_digest: str
    cone_digests: dict[str, str]
    source_spans: dict[str, SourceSpanRecord]
    four_state: bool = False
    modular: bool = False
    transitive_cone_digests: dict[str, str] = field(default_factory=dict)
    contracts: dict[str, dict[str, object]] = field(default_factory=dict)

    def to_dict(self) -> dict[str, object]:
        return {
            "four_state": self.four_state,
            "modular": self.modular,
            "subgraph_digest": self.subgraph_digest,
            "cone_digests": dict(self.cone_digests),
            "transitive_cone_digests": dict(self.transitive_cone_digests),
            "contracts": dict(self.contracts),
            "nodes": dict(self.nodes),
            "tables": dict(self.tables),
            "fifos": list(self.fifos),
            "init": dict(self.init),
            "next": dict(self.next_map),
            "outputs": dict(self.outputs),
            "order": list(self.order),
            "state_groups": {k: list(v) for k, v in self.state_groups.items()},
            "payload_only_inputs": list(self.payload_only_inputs),
            "bit_slice_symmetric_inputs": list(self.bit_slice_symmetric_inputs),
            "source_spans": {k: v.to_dict() for k, v in self.source_spans.items()},
        }

    def transitive_digest_for(self, targets: str | Sequence[str] | None = None) -> str:
        """Return a deterministic cross-cycle transitive state-closure digest for ``targets``."""

        tmap = self.transitive_cone_digests or _compute_transitive_cone_digests(
            nodes=self.nodes,
            tables=self.tables,
            init=self.init,
            next_map=self.next_map,
            outputs=self.outputs,
            cone_digests=self.cone_digests,
            four_state=self.four_state,
        )
        if not targets:
            items = sorted(tmap.items())
        else:
            target_iter = [targets] if isinstance(targets, str) else list(targets)
            keys: list[str] = []
            for t in target_iter:
                if t in tmap:
                    keys.append(t)
                elif f"state:{t}" in tmap:
                    keys.append(f"state:{t}")
                elif f"output:{t}" in tmap:
                    keys.append(f"output:{t}")
            items = [(k, tmap[k]) for k in sorted(set(keys))]
        return _sha256_hex("|".join(f"{k}={v}" for k, v in items))

    def cone_of_influence(self, targets: Sequence[str]) -> list[str]:
        """Return ordered SSA node IDs in the backward cone of ``targets``."""

        roots: list[str] = []
        for target in targets:
            if target in self.outputs:
                roots.append(self.outputs[target])
            elif target in self.next_map:
                roots.append(self.next_map[target])
            elif target in self.nodes:
                roots.append(target)
        visited: set[str] = set()
        stack = list(roots)
        while stack:
            curr = stack.pop()
            if curr in visited or curr not in self.nodes:
                continue
            visited.add(curr)
            raw_args = self.nodes[curr].get("args", [])
            if isinstance(raw_args, list):
                for arg in raw_args:
                    if isinstance(arg, str):
                        stack.append(arg)
        ordered = [nid for nid in self.order if nid in visited]
        leaves = sorted(visited - set(ordered))
        return [*leaves, *ordered]

    def localize_cone_sources(self, targets: Sequence[str]) -> list[dict[str, object]]:
        """Map backward SSA cone of ``targets`` to deduplicated Python source lines."""

        cone = self.cone_of_influence(targets)
        seen_keys: set[tuple[str, int, str]] = set()
        rows: list[dict[str, object]] = []
        for nid in cone:
            span = self.source_spans.get(nid)
            if span is None:
                continue
            op_name = str(self.nodes[nid].get("op", ""))
            key = (span.path, span.line, op_name)
            if key in seen_keys:
                continue
            seen_keys.add(key)
            rows.append(
                {
                    "node": nid,
                    "op": op_name,
                    **span.to_dict(),
                }
            )
        rows.sort(
            key=lambda item: (
                str(item["path"]),
                int(item["line"]),  # type: ignore[arg-type]
            )
        )
        return rows

    def build_z3_step(
        self,
        *,
        four_state: bool = False,
        bit_slice_width: int | None = None,
        state_symbol_prefix: str = "",
        prefixed_states: set[str] | None = None,
    ) -> Z3StepEncoding:
        """Compile this ``GfirStepGraph`` into Z3 2-state/Array or 4-state equations."""

        z3 = _load_z3()

        slice_terms: set[str] = set()
        if bit_slice_width is not None:
            if bit_slice_width < 1:
                raise ValueError("bit_slice_width must be >= 1")
            sym_in = {f"i_{name}" for name in self.bit_slice_symmetric_inputs}
            for nid, meta in self.nodes.items():
                op = str(meta["op"])
                w = int(meta["width"])  # type: ignore[arg-type]
                if w <= bit_slice_width:
                    continue
                if op == "input" and nid in sym_in:
                    slice_terms.add(nid)
                elif op in (
                    "state",
                    "table_state",
                    "select",
                    "table_select",
                    "table_read",
                    "table_store",
                    "not",
                    "and",
                    "or",
                    "xor",
                ):
                    slice_terms.add(nid)
                elif op in ("const", "table_const") and (
                    len(set(str(meta.get("bits", "")))) <= 1
                ):
                    slice_terms.add(nid)

            # Co-inductive unification: keep only bit-slice-homomorphic cones.
            changed = True
            while changed:
                changed = False
                for nid in self.order:
                    meta = self.nodes[nid]
                    op = str(meta["op"])
                    raw_args = meta.get("args", [])
                    args = [str(a) for a in raw_args]  # type: ignore[union-attr]
                    if op in ("select", "table_select"):
                        if args[0] in slice_terms:
                            slice_terms.remove(args[0])
                            changed = True
                        group: tuple[str, ...] = (nid, args[1], args[2])
                        if any(g in slice_terms for g in group) and not all(
                            g in slice_terms for g in group
                        ):
                            for g in group:
                                slice_terms.discard(g)
                            changed = True
                    elif op == "table_read":
                        if args[1] in slice_terms:
                            slice_terms.remove(args[1])
                            changed = True
                        group = (nid, args[0])
                        if any(g in slice_terms for g in group) and not all(
                            g in slice_terms for g in group
                        ):
                            for g in group:
                                slice_terms.discard(g)
                            changed = True
                    elif op == "table_store":
                        if args[1] in slice_terms:
                            slice_terms.remove(args[1])
                            changed = True
                        group = (nid, args[0], args[2])
                        if any(g in slice_terms for g in group) and not all(
                            g in slice_terms for g in group
                        ):
                            for g in group:
                                slice_terms.discard(g)
                            changed = True
                    elif op in ("not", "and", "or", "xor"):
                        group = (nid, *args)
                        if any(g in slice_terms for g in group) and not all(
                            g in slice_terms for g in group
                        ):
                            for g in group:
                                slice_terms.discard(g)
                            changed = True
                    else:
                        for g in (nid, *args):
                            if g in slice_terms:
                                slice_terms.remove(g)
                                changed = True
                for st_name, nxt_id in self.next_map.items():
                    q_id = f"q_{st_name}"
                    if (q_id in slice_terms) != (nxt_id in slice_terms):
                        slice_terms.discard(q_id)
                        slice_terms.discard(nxt_id)
                        changed = True

        def eff_width(nid: str, raw_w: int) -> int:
            if (
                bit_slice_width is not None
                and nid in slice_terms
                and raw_w > bit_slice_width
            ):
                return bit_slice_width
            return raw_w

        terms: dict[str, object] = {}
        inputs: dict[str, object] = {}
        states: dict[str, object] = {}
        tables: dict[str, object] = {}
        well_formed: list[object] = []

        for nid, meta in sorted(self.nodes.items()):
            op = str(meta["op"])
            w = eff_width(nid, int(meta["width"]))  # type: ignore[arg-type]
            if op == "input":
                port = nid.removeprefix("i_")
                if four_state:
                    fs_val, fs_ok = _fs_sym(z3, nid, w)
                    terms[nid] = fs_val
                    inputs[port] = fs_val
                    well_formed.append(fs_ok)
                else:
                    bv = z3.BitVec(nid, w)
                    terms[nid] = bv
                    inputs[port] = bv
            elif op == "state":
                st = nid.removeprefix("q_")
                use_pfx = prefixed_states is None or st in prefixed_states
                sym_name = f"{state_symbol_prefix}{nid}" if use_pfx else nid
                if four_state:
                    fs_val, fs_ok = _fs_sym(z3, sym_name, w)
                    terms[nid] = fs_val
                    states[st] = fs_val
                    well_formed.append(fs_ok)
                else:
                    bv = z3.BitVec(sym_name, w)
                    terms[nid] = bv
                    states[st] = bv
            elif op == "table_state":
                st = nid.removeprefix("q_")
                use_pfx = prefixed_states is None or st in prefixed_states
                sym_name = f"{state_symbol_prefix}{nid}" if use_pfx else nid
                tinfo = self.tables[st]
                tsize = int(tinfo["size"])  # type: ignore[arg-type]
                idx_w = int(tinfo["index_width"])  # type: ignore[arg-type]
                elem_w = eff_width(nid, int(tinfo["element_width"]))  # type: ignore[arg-type]
                idx_sort = z3.BitVecSort(idx_w)
                elem_sort = z3.BitVecSort(elem_w)
                if four_state:
                    fs_tbl = FourStateTableVec(
                        size=tsize,
                        index_width=idx_w,
                        element_width=elem_w,
                        value=z3.Array(f"{sym_name}_v", idx_sort, elem_sort),
                        known=z3.Array(f"{sym_name}_k", idx_sort, elem_sort),
                        z=z3.Array(f"{sym_name}_z", idx_sort, elem_sort),
                        kind="leaf",
                    )
                    terms[nid] = fs_tbl
                    tables[st] = fs_tbl
                else:
                    arr = z3.Array(sym_name, idx_sort, elem_sort)
                    terms[nid] = arr
                    tables[st] = arr

        for nid in self.order:
            meta = self.nodes[nid]
            op = str(meta["op"])
            w = eff_width(nid, int(meta["width"]))  # type: ignore[arg-type]
            args = [str(a) for a in meta.get("args", [])]  # type: ignore[union-attr]
            if four_state:
                terms[nid] = _eval_node_four_state(
                    z3, op, w, meta, args, terms, self.tables
                )
            else:
                terms[nid] = _eval_node_two_state(
                    z3, op, w, meta, args, terms, self.tables
                )

        next_states: dict[str, object] = {}
        next_tables: dict[str, object] = {}
        for st, nxt_id in self.next_map.items():
            if st in self.tables:
                next_tables[st] = terms[nxt_id]
            else:
                next_states[st] = terms[nxt_id]

        outputs = {out_name: terms[out_id] for out_name, out_id in self.outputs.items()}
        return Z3StepEncoding(
            four_state=four_state,
            inputs=inputs,
            states=states,
            tables=tables,
            next_states=next_states,
            next_tables=next_tables,
            outputs=outputs,
            well_formed=tuple(well_formed),
            terms=terms,
        )


def _resize_bv(z3: ModuleType, term: object, target_w: int) -> object:
    curr_w = int(term.size())  # type: ignore[attr-defined]
    if curr_w == target_w:
        return term
    if curr_w > target_w:
        return z3.Extract(target_w - 1, 0, term)
    return z3.ZeroExt(target_w - curr_w, term)


def _normalize_shift_amount(z3: ModuleType, amt: object, target_w: int) -> object:
    amt_w = int(amt.size())  # type: ignore[attr-defined]
    if amt_w == target_w:
        return amt
    if amt_w < target_w:
        return z3.ZeroExt(target_w - amt_w, amt)
    hi = z3.Extract(amt_w - 1, target_w, amt)
    lo = z3.Extract(target_w - 1, 0, amt)
    return z3.If(
        hi != z3.BitVecVal(0, amt_w - target_w),
        z3.BitVecVal((1 << target_w) - 1, target_w),
        lo,
    )


def _eval_node_two_state(
    z3: ModuleType,
    op: str,
    width: int,
    meta: Mapping[str, object],
    args: list[str],
    terms: Mapping[str, object],
    tables: Mapping[str, Mapping[str, object]],
) -> object:
    if op == "const":
        bits = str(meta["bits"])[-width:].rjust(width, "0")
        clean_bits = "".join("1" if ch == "1" else "0" for ch in bits)
        return z3.BitVecVal(int(clean_bits, 2), width)
    if op == "is_known":
        return z3.BitVecVal(1, 1)
    if op == "not":
        return ~terms[args[0]]  # type: ignore[operator]
    if op == "and":
        return terms[args[0]] & terms[args[1]]  # type: ignore[operator]
    if op == "or":
        return terms[args[0]] | terms[args[1]]  # type: ignore[operator]
    if op == "xor":
        return terms[args[0]] ^ terms[args[1]]  # type: ignore[operator]
    if op == "add":
        return terms[args[0]] + terms[args[1]]  # type: ignore[operator]
    if op == "sub":
        return terms[args[0]] - terms[args[1]]  # type: ignore[operator]
    if op == "mul":
        return terms[args[0]] * terms[args[1]]  # type: ignore[operator]
    if op == "shl":
        cnt = _normalize_shift_amount(z3, terms[args[1]], width)
        return terms[args[0]] << cnt  # type: ignore[operator]
    if op == "lshr":
        cnt = _normalize_shift_amount(z3, terms[args[1]], width)
        return z3.LShR(terms[args[0]], cnt)
    if op == "ashr":
        cnt = _normalize_shift_amount(z3, terms[args[1]], width)
        return terms[args[0]] >> cnt  # type: ignore[operator]
    if op in ("eq", "case_eq"):
        return z3.If(
            terms[args[0]] == terms[args[1]], z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)
        )
    if op == "ne":
        return z3.If(
            terms[args[0]] != terms[args[1]], z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)
        )
    if op in ("ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge"):
        pred_map = {
            "ult": z3.ULT,
            "ule": z3.ULE,
            "ugt": z3.UGT,
            "uge": z3.UGE,
            "slt": lambda a, b: a < b,
            "sle": lambda a, b: a <= b,
            "sgt": lambda a, b: a > b,
            "sge": lambda a, b: a >= b,
        }
        return z3.If(
            pred_map[op](terms[args[0]], terms[args[1]]),
            z3.BitVecVal(1, 1),
            z3.BitVecVal(0, 1),
        )
    if op in ("select", "table_select"):
        return z3.If(
            terms[args[0]] == z3.BitVecVal(1, 1), terms[args[1]], terms[args[2]]
        )
    if op == "concat":
        return z3.Concat(*[terms[a] for a in args])
    if op == "extract":
        low = int(meta["low"])  # type: ignore[arg-type]
        return z3.Extract(low + width - 1, low, terms[args[0]])
    if op == "resize":
        mode = str(meta["mode"])
        src = terms[args[0]]
        src_w = int(src.size())  # type: ignore[attr-defined]
        if mode == "trunc":
            return z3.Extract(width - 1, 0, src)
        if mode == "sext":
            return z3.SignExt(width - src_w, src)
        return z3.ZeroExt(width - src_w, src)
    if op == "table_const":
        tname = str(meta["table"])
        tinfo = tables[tname]
        idx_w = int(tinfo["index_width"])  # type: ignore[arg-type]
        elem_w = int(tinfo["element_width"])  # type: ignore[arg-type]
        bits = str(meta.get("bits", "0" * elem_w))[-elem_w:]
        clean_bits = "".join("1" if ch == "1" else "0" for ch in bits)
        return z3.K(z3.BitVecSort(idx_w), z3.BitVecVal(int(clean_bits, 2), elem_w))
    if op == "table_read":
        arr = terms[args[0]]
        idx_w = int(arr.domain().size())  # type: ignore[attr-defined]
        return z3.Select(arr, _resize_bv(z3, terms[args[1]], idx_w))
    if op == "table_store":
        arr = terms[args[0]]
        tname = str(meta["table"])
        tsize = int(tables[tname]["size"])  # type: ignore[arg-type]
        idx_w = int(arr.domain().size())  # type: ignore[attr-defined]
        raw_idx = terms[args[1]]
        cmp_w = max(int(raw_idx.size()), idx_w + 1)  # type: ignore[attr-defined]
        in_bounds = z3.ULT(_resize_bv(z3, raw_idx, cmp_w), z3.BitVecVal(tsize, cmp_w))
        return z3.If(
            in_bounds,
            z3.Store(arr, _resize_bv(z3, raw_idx, idx_w), terms[args[2]]),
            arr,
        )
    raise ValueError(f"unsupported two-state GfirStepGraph opcode: {op}")


def _decode_pattern4_ints(bits: str, width: int) -> tuple[int, int, int]:
    sliced = bits[-width:].rjust(width, "0")
    v_int = 0
    k_int = 0
    z_int = 0
    for ch in sliced.lower():
        v_int <<= 1
        k_int <<= 1
        z_int <<= 1
        if ch == "0":
            k_int |= 1
        elif ch == "1":
            v_int |= 1
            k_int |= 1
        elif ch == "z":
            z_int |= 1
    return v_int, k_int, z_int


def _eval_node_four_state(
    z3: ModuleType,
    op: str,
    width: int,
    meta: Mapping[str, object],
    args: list[str],
    terms: Mapping[str, object],
    tables: Mapping[str, Mapping[str, object]] | None = None,
) -> FourStateVec | FourStateTableVec:
    if op == "const":
        bits = str(meta["bits"])[-width:]
        v_int, k_int, z_int = _decode_pattern4_ints(bits, width)
        return FourStateVec(
            width=width,
            value=z3.BitVecVal(v_int, width),
            known=z3.BitVecVal(k_int, width),
            z=z3.BitVecVal(z_int, width),
        )
    if op == "not":
        return _fs_not(z3, terms[args[0]])  # type: ignore[arg-type]
    if op == "and":
        return _fs_and(z3, terms[args[0]], terms[args[1]])  # type: ignore[arg-type]
    if op == "or":
        return _fs_or(z3, terms[args[0]], terms[args[1]])  # type: ignore[arg-type]
    if op == "xor":
        lhs: FourStateVec = terms[args[0]]  # type: ignore[assignment]
        rhs: FourStateVec = terms[args[1]]  # type: ignore[assignment]
        return FourStateVec(
            width=width,
            value=lhs.value ^ rhs.value,  # type: ignore[operator]
            known=lhs.known & rhs.known,  # type: ignore[operator]
            z=z3.BitVecVal(0, width),
        )
    if op == "select":
        return _fs_select(
            z3,
            terms[args[0]],  # type: ignore[arg-type]
            terms[args[1]],  # type: ignore[arg-type]
            terms[args[2]],  # type: ignore[arg-type]
        )
    if op == "concat":
        parts: list[FourStateVec] = [terms[a] for a in args]  # type: ignore[misc]
        return FourStateVec(
            width=width,
            value=z3.Concat(*[p.value for p in parts]),
            known=z3.Concat(*[p.known for p in parts]),
            z=z3.Concat(*[p.z for p in parts]),
        )
    if op == "extract":
        low = int(meta["low"])  # type: ignore[arg-type]
        src: FourStateVec = terms[args[0]]  # type: ignore[assignment]
        return FourStateVec(
            width=width,
            value=z3.Extract(low + width - 1, low, src.value),
            known=z3.Extract(low + width - 1, low, src.known),
            z=z3.Extract(low + width - 1, low, src.z),
        )
    if op == "resize":
        mode = str(meta["mode"])
        src_fs: FourStateVec = terms[args[0]]  # type: ignore[assignment]
        if mode == "trunc":
            return FourStateVec(
                width=width,
                value=z3.Extract(width - 1, 0, src_fs.value),
                known=z3.Extract(width - 1, 0, src_fs.known),
                z=z3.Extract(width - 1, 0, src_fs.z),
            )
        pad = width - src_fs.width
        if mode == "sext":
            return FourStateVec(
                width=width,
                value=z3.SignExt(pad, src_fs.value),
                known=z3.SignExt(pad, src_fs.known),
                z=z3.SignExt(pad, src_fs.z),
            )
        return FourStateVec(
            width=width,
            value=z3.ZeroExt(pad, src_fs.value),
            known=z3.Concat(z3.BitVecVal((1 << pad) - 1, pad), src_fs.known),
            z=z3.ZeroExt(pad, src_fs.z),
        )
    if op == "case_eq":
        lhs = terms[args[0]]  # type: ignore[assignment]
        rhs = terms[args[1]]  # type: ignore[assignment]
        zeros = z3.BitVecVal(0, lhs.width)
        same = z3.And(
            lhs.known == rhs.known,
            lhs.z == rhs.z,
            ((lhs.value ^ rhs.value) & lhs.known) == zeros,  # type: ignore[operator]
        )
        return FourStateVec(
            width=1,
            value=z3.If(same, z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)),
            known=z3.BitVecVal(1, 1),
            z=z3.BitVecVal(0, 1),
        )
    if op in ("eq", "ne"):
        lhs = terms[args[0]]  # type: ignore[assignment]
        rhs = terms[args[1]]  # type: ignore[assignment]
        zeros = z3.BitVecVal(0, lhs.width)
        ones = z3.BitVecVal((1 << lhs.width) - 1, lhs.width)
        known_mask = lhs.known & rhs.known  # type: ignore[operator]
        diff = ((lhs.value ^ rhs.value) & known_mask) != zeros  # type: ignore[operator]
        full_k = known_mask == ones
        on_diff = z3.BitVecVal(1 if op == "ne" else 0, 1)
        on_eq = z3.BitVecVal(1 if op == "eq" else 0, 1)
        return FourStateVec(
            width=1,
            value=z3.If(diff, on_diff, z3.If(full_k, on_eq, z3.BitVecVal(0, 1))),
            known=z3.If(z3.Or(diff, full_k), z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)),
            z=z3.BitVecVal(0, 1),
        )
    if op in ("ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge"):
        lhs = terms[args[0]]  # type: ignore[assignment]
        rhs = terms[args[1]]  # type: ignore[assignment]
        ones = z3.BitVecVal((1 << lhs.width) - 1, lhs.width)
        full_k = (lhs.known & rhs.known) == ones  # type: ignore[operator]
        pred_map = {
            "ult": z3.ULT,
            "ule": z3.ULE,
            "ugt": z3.UGT,
            "uge": z3.UGE,
            "slt": lambda a, b: a < b,
            "sle": lambda a, b: a <= b,
            "sgt": lambda a, b: a > b,
            "sge": lambda a, b: a >= b,
        }
        holds = pred_map[op](lhs.value, rhs.value)
        return FourStateVec(
            width=1,
            value=z3.If(
                full_k,
                z3.If(holds, z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)),
                z3.BitVecVal(0, 1),
            ),
            known=z3.If(full_k, z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)),
            z=z3.BitVecVal(0, 1),
        )
    if op in ("add", "sub", "mul"):
        lhs = terms[args[0]]  # type: ignore[assignment]
        rhs = terms[args[1]]  # type: ignore[assignment]
        ones = z3.BitVecVal((1 << width) - 1, width)
        full_k = (lhs.known & rhs.known) == ones  # type: ignore[operator]
        if op == "add":
            res_v = lhs.value + rhs.value  # type: ignore[operator]
        elif op == "sub":
            res_v = lhs.value - rhs.value  # type: ignore[operator]
        else:
            res_v = lhs.value * rhs.value  # type: ignore[operator]
        return FourStateVec(
            width=width,
            value=z3.If(full_k, res_v, z3.BitVecVal(0, width)),
            known=z3.If(full_k, ones, z3.BitVecVal(0, width)),
            z=z3.BitVecVal(0, width),
        )
    if op in ("shl", "lshr", "ashr"):
        lhs = terms[args[0]]  # type: ignore[assignment]
        rhs = terms[args[1]]  # type: ignore[assignment]
        amt_ones = z3.BitVecVal((1 << rhs.width) - 1, rhs.width)
        amt_k = rhs.known == amt_ones
        cnt = _normalize_shift_amount(z3, rhs.value, width)
        ones_w = z3.BitVecVal((1 << width) - 1, width)
        zeros_w = z3.BitVecVal(0, width)
        if op == "shl":
            sh_v = lhs.value << cnt  # type: ignore[operator]
            fill = ~(ones_w << cnt)
            sh_k = (lhs.known << cnt) | fill  # type: ignore[operator]
            sh_z = lhs.z << cnt  # type: ignore[operator]
        elif op == "lshr":
            sh_v = z3.LShR(lhs.value, cnt)
            fill = ~z3.LShR(ones_w, cnt)
            sh_k = z3.LShR(lhs.known, cnt) | fill
            sh_z = z3.LShR(lhs.z, cnt)
        else:
            sh_v = lhs.value >> cnt  # type: ignore[operator]
            sh_k = lhs.known >> cnt  # type: ignore[operator]
            sh_z = lhs.z >> cnt  # type: ignore[operator]
        return FourStateVec(
            width=width,
            value=z3.If(amt_k, sh_v, zeros_w),
            known=z3.If(amt_k, sh_k, zeros_w),
            z=z3.If(amt_k, sh_z, zeros_w),
        )
    if op == "is_known":
        src_k: FourStateVec = terms[args[0]]  # type: ignore[assignment]
        ones_k = z3.BitVecVal((1 << src_k.width) - 1, src_k.width)
        return FourStateVec(
            width=1,
            value=z3.If(src_k.known == ones_k, z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)),
            known=z3.BitVecVal(1, 1),
            z=z3.BitVecVal(0, 1),
        )
    if op == "table_const":
        tbl_map = tables or {}
        tname = str(meta["table"])
        tinfo = tbl_map[tname]
        tsize = int(tinfo["size"])  # type: ignore[arg-type]
        idx_w = int(tinfo["index_width"])  # type: ignore[arg-type]
        elem_w = width
        bits = str(meta.get("bits", "0" * elem_w))
        v_i, k_i, z_i = _decode_pattern4_ints(bits, elem_w)
        c_elem = FourStateVec(
            width=elem_w,
            value=z3.BitVecVal(v_i, elem_w),
            known=z3.BitVecVal(k_i, elem_w),
            z=z3.BitVecVal(z_i, elem_w),
        )
        return FourStateTableVec(
            size=tsize,
            index_width=idx_w,
            element_width=elem_w,
            value=None,
            known=None,
            z=None,
            kind="const",
            const_elem=c_elem,
        )
    if op == "table_read":
        tbl: FourStateTableVec = terms[args[0]]  # type: ignore[assignment]
        idx_fs: FourStateVec = terms[args[1]]  # type: ignore[assignment]
        idx_ones = z3.BitVecVal((1 << idx_fs.width) - 1, idx_fs.width)
        cmp_w = max(idx_fs.width, tbl.index_width + 1)
        ok_read = z3.And(
            idx_fs.known == idx_ones,
            z3.ULT(
                _resize_bv(z3, idx_fs.value, cmp_w),
                z3.BitVecVal(tbl.size, cmp_w),
            ),
        )
        norm_idx = _resize_bv(z3, idx_fs.value, tbl.index_width)
        zeros_e = z3.BitVecVal(0, tbl.element_width)
        slot_elem = tbl.read_known_inbounds(z3, norm_idx)
        return FourStateVec(
            width=tbl.element_width,
            value=z3.If(ok_read, slot_elem.value, zeros_e),
            known=z3.If(ok_read, slot_elem.known, zeros_e),
            z=z3.If(ok_read, slot_elem.z, zeros_e),
        )
    if op == "table_store":
        tbl = terms[args[0]]  # type: ignore[assignment]
        idx_fs = terms[args[1]]  # type: ignore[assignment]
        val_fs: FourStateVec = terms[args[2]]  # type: ignore[assignment]
        return FourStateTableVec(
            size=tbl.size,
            index_width=tbl.index_width,
            element_width=tbl.element_width,
            value=tbl.value,
            known=tbl.known,
            z=tbl.z,
            kind="store",
            store_op=(tbl, idx_fs, val_fs),
        )
    if op == "table_select":
        cond_fs: FourStateVec = terms[args[0]]  # type: ignore[assignment]
        t_tbl: FourStateTableVec = terms[args[1]]  # type: ignore[assignment]
        f_tbl: FourStateTableVec = terms[args[2]]  # type: ignore[assignment]
        return FourStateTableVec(
            size=t_tbl.size,
            index_width=t_tbl.index_width,
            element_width=t_tbl.element_width,
            value=f_tbl.value,
            known=f_tbl.known,
            z=f_tbl.z,
            kind="select",
            select_op=(cond_fs, t_tbl, f_tbl),
        )
    raise ValueError(f"unsupported four-state GfirStepGraph opcode: {op}")


def load_gfir_step_graph(
    source: Path | Mapping[str, object],
    *,
    four_state: bool = False,
    modular: bool = False,
) -> GfirStepGraph:
    """Load a ``GfirStepGraph`` from a JSON dict, ``graph.json``, or ``.mlir`` file."""

    if isinstance(source, Path):
        if source.suffix == ".mlir":
            import tempfile

            with tempfile.TemporaryDirectory(prefix="pycircuit-gfir-graph-") as tmp:
                graph_path = Path(tmp) / "graph.json"
                export_gfir_smt(
                    source,
                    graph_out=graph_path,
                    four_state=four_state,
                    modular=modular,
                )
                payload = json.loads(graph_path.read_text(encoding="utf-8"))
        else:
            payload = json.loads(source.read_text(encoding="utf-8"))
    else:
        payload = dict(source)

    spans: dict[str, SourceSpanRecord] = {}
    raw_spans = payload.get("source_spans", {})
    if isinstance(raw_spans, dict):
        for nid, sdict in raw_spans.items():
            if isinstance(sdict, dict):
                spans[str(nid)] = SourceSpanRecord(
                    path=str(sdict["path"]),
                    line=int(sdict["line"]),
                    column=int(sdict.get("column", 1)),
                    end_line=int(sdict.get("end_line", sdict["line"])),
                    end_column=int(sdict.get("end_column", 1)),
                )

    raw_groups = payload.get("state_groups", {})
    groups = (
        {str(k): tuple(str(x) for x in v) for k, v in raw_groups.items()}
        if isinstance(raw_groups, dict)
        else {}
    )
    raw_cones = payload.get("cone_digests", {})
    cones = (
        {str(k): str(v) for k, v in raw_cones.items()}
        if isinstance(raw_cones, dict)
        else {}
    )
    digest = str(payload.get("subgraph_digest", ""))
    if not digest:
        digest = _sha256_hex(json.dumps(payload.get("next", {}), sort_keys=True))

    p_any: dict[str, Any] = dict(payload)
    nodes_d = {str(k): dict(v) for k, v in p_any["nodes"].items()}
    tables_d = {str(k): dict(v) for k, v in p_any.get("tables", {}).items()}
    init_d = {str(k): str(v) for k, v in p_any.get("init", {}).items()}
    next_d = {str(k): str(v) for k, v in p_any.get("next", {}).items()}
    out_d = {str(k): str(v) for k, v in p_any.get("outputs", {}).items()}
    is_4s = bool(p_any.get("four_state", False))
    raw_tcones = p_any.get("transitive_cone_digests", {})
    tcones = (
        {str(k): str(v) for k, v in raw_tcones.items()}
        if isinstance(raw_tcones, dict) and raw_tcones
        else _compute_transitive_cone_digests(
            nodes=nodes_d,
            tables=tables_d,
            init=init_d,
            next_map=next_d,
            outputs=out_d,
            cone_digests=cones,
            four_state=is_4s,
        )
    )
    raw_contracts = p_any.get("contracts", {})
    contracts_d = (
        {str(k): dict(v) for k, v in raw_contracts.items() if isinstance(v, Mapping)}
        if isinstance(raw_contracts, Mapping)
        else {}
    )
    return GfirStepGraph(
        nodes=nodes_d,
        tables=tables_d,
        fifos=tuple(dict(x) for x in p_any.get("fifos", [])),
        init=init_d,
        next_map=next_d,
        outputs=out_d,
        order=tuple(str(x) for x in p_any.get("order", [])),
        state_groups=groups,
        payload_only_inputs=tuple(str(x) for x in p_any.get("payload_only_inputs", [])),
        bit_slice_symmetric_inputs=tuple(
            str(x) for x in p_any.get("bit_slice_symmetric_inputs", [])
        ),
        subgraph_digest=digest,
        cone_digests=cones,
        source_spans=spans,
        four_state=is_4s,
        modular=bool(p_any.get("modular", False)),
        transitive_cone_digests=tcones,
        contracts=contracts_d,
    )


# ---------------------------------------------------------------------------
# Confined @ac.module AST -> GfirStepGraph lowering (0 execution, full spans)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _ScalarType:
    width: int


@dataclass(frozen=True)
class _StructDef:
    name: str
    fields: tuple[tuple[str, _HwType, int], ...]

    @property
    def packed_width(self) -> int:
        total = 0
        for _, ftype, _ in self.fields:
            if isinstance(ftype, _ScalarType):
                total += ftype.width
            elif isinstance(ftype, _StructDef):
                total += ftype.packed_width
            else:
                raise ValueError("Table cannot appear inside Struct")
        return total


@dataclass(frozen=True)
class _TableDef:
    element_width: int
    size: int
    element_struct: _StructDef | None = None

    @property
    def index_width(self) -> int:
        return max(1, (self.size - 1).bit_length())


_HwType = _ScalarType | _StructDef | _TableDef


@dataclass(frozen=True)
class _ScalarTerm:
    term: str
    width: int


@dataclass(frozen=True)
class _StructTerm:
    struct_def: _StructDef
    fields: dict[str, _HwTerm]


@dataclass(frozen=True)
class _TableTerm:
    table_name: str
    table_def: _TableDef
    term: str


_HwTerm = _ScalarTerm | _StructTerm | _TableTerm


class _AstGraphBuilder:
    def __init__(
        self,
        captured: _CapturedSourceFile,
        structs: dict[str, _StructDef],
        consts: dict[str, int],
    ) -> None:
        self.captured = captured
        self.structs = structs
        self.consts = consts
        self.nodes: dict[str, dict[str, object]] = {}
        self.tables: dict[str, dict[str, object]] = {}
        self.init: dict[str, str] = {}
        self.next_map: dict[str, str] = {}
        self.outputs: dict[str, str] = {}
        self.order: list[str] = []
        self.spans: dict[str, SourceSpanRecord] = {}
        self.digests: dict[str, str] = {}
        self.input_names: list[str] = []
        self.state_names: list[str] = []
        self.state_committed: dict[str, str] = {}
        self.state_candidate: dict[str, str] = {}
        self.interpreted: set[str] = set()
        self.cross_bit: set[str] = set()
        self.select_edges: list[tuple[str, str, str]] = []
        self.bitwise_edges: list[tuple[str, tuple[str, ...]]] = []
        self.contracts: dict[str, dict[str, object]] = {}
        self.methods: dict[str, ast.FunctionDef] = {}
        self.state_types_ref: dict[str, _HwType] = {}
        self.serial = 0

    def _span(self, node: ast.AST) -> SourceSpanRecord:
        sp = self.captured.span_for(node)
        rel = sp.path.relative_to(self.captured.source_root).as_posix()
        return SourceSpanRecord(
            path=rel,
            line=sp.line,
            column=sp.codepoint_column,
            end_line=sp.end_line,
            end_column=sp.end_codepoint_column,
        )

    def resolve_type(self, ann: ast.AST) -> _HwType:
        if isinstance(ann, ast.Attribute) and isinstance(ann.value, ast.Name):
            if ann.attr.startswith("u") and ann.attr[1:].isdigit():
                return _ScalarType(int(ann.attr[1:]))
        if isinstance(ann, ast.Name):
            if ann.id in self.structs:
                return self.structs[ann.id]
            if ann.id.startswith("u") and ann.id[1:].isdigit():
                return _ScalarType(int(ann.id[1:]))
        if isinstance(ann, ast.Subscript):
            base_attr = (
                ann.value.attr
                if isinstance(ann.value, ast.Attribute)
                else (ann.value.id if isinstance(ann.value, ast.Name) else "")
            )
            if base_attr == "bits":
                w = self._eval_static_int(ann.slice)
                return _ScalarType(w)
            if base_attr == "table":
                if not isinstance(ann.slice, ast.Tuple) or len(ann.slice.elts) != 2:
                    raise ValueError("ac.table requires [Size, ElemType]")
                first_elt, second_elt = ann.slice.elts
                try:
                    sz = self._eval_static_int(first_elt)
                    elem_t = self.resolve_type(second_elt)
                except ValueError:
                    elem_t = self.resolve_type(first_elt)
                    sz = self._eval_static_int(second_elt)
                if isinstance(elem_t, _ScalarType):
                    return _TableDef(element_width=elem_t.width, size=sz)
                if isinstance(elem_t, _StructDef):
                    return _TableDef(
                        element_width=elem_t.packed_width,
                        size=sz,
                        element_struct=elem_t,
                    )
                raise ValueError(
                    "captured ac.table element must be scalar Bits or Struct"
                )
        raise ValueError(f"unsupported hardware type annotation: {ast.dump(ann)}")

    def _eval_static_int(self, node: ast.AST) -> int:
        if isinstance(node, ast.Constant) and isinstance(node.value, int):
            return int(node.value)
        if isinstance(node, ast.Name) and node.id in self.consts:
            return self.consts[node.id]
        if isinstance(node, ast.BinOp):
            lhs = self._eval_static_int(node.left)
            rhs = self._eval_static_int(node.right)
            if isinstance(node.op, ast.Add):
                return lhs + rhs
            if isinstance(node.op, ast.Sub):
                return lhs - rhs
            if isinstance(node.op, ast.Mult):
                return lhs * rhs
            if isinstance(node.op, ast.LShift):
                return lhs << rhs
        raise ValueError(f"cannot evaluate static integer: {ast.dump(node)}")

    def _emit_op(
        self,
        op: str,
        width: int,
        args: list[str],
        ast_node: ast.AST,
        *,
        attrs: dict[str, object] | None = None,
        extra_digest: str = "",
    ) -> _ScalarTerm:
        nid = f"v{self.serial}"
        self.serial += 1
        entry: dict[str, object] = {"op": op, "width": width, "args": list(args)}
        if attrs:
            entry.update(attrs)
        self.nodes[nid] = entry
        self.order.append(nid)
        self.spans[nid] = self._span(ast_node)

        seed = f"op:{op}:{width}:{extra_digest}:" + ":".join(
            self.digests.get(a, a) for a in args
        )
        self.digests[nid] = _sha256_hex(seed)

        if op in ("select", "table_select"):
            self.interpreted.add(args[0])
            self.select_edges.append((nid, args[1], args[2]))
            self.cross_bit.add(args[0])
            self.bitwise_edges.append((nid, (args[1], args[2])))
        elif op == "table_read":
            self.interpreted.add(args[1])
            self.cross_bit.add(args[1])
        elif op == "table_store":
            self.interpreted.add(args[1])
            self.cross_bit.add(args[1])
            self.select_edges.append((nid, args[2], args[0]))
            self.bitwise_edges.append((nid, (args[2], args[0])))
        else:
            for a in args:
                self.interpreted.add(a)
            if op in ("not", "and", "or", "xor"):
                if args:
                    self.bitwise_edges.append((nid, tuple(args)))
            else:
                for a in args:
                    self.cross_bit.add(a)
        return _ScalarTerm(nid, width)

    def _const_term(self, value: int, width: int, ast_node: ast.AST) -> _ScalarTerm:
        masked = value & ((1 << width) - 1)
        bits = f"{masked:0{width}b}"
        return self._emit_op(
            "const", width, [], ast_node, attrs={"bits": bits}, extra_digest=bits
        )

    def _bind_input(self, prefix: str, hw_type: _HwType, ast_node: ast.AST) -> _HwTerm:
        if isinstance(hw_type, _ScalarType):
            tid = f"i_{prefix}"
            self.input_names.append(prefix)
            self.nodes[tid] = {"op": "input", "width": hw_type.width, "args": []}
            self.spans[tid] = self._span(ast_node)
            self.digests[tid] = _sha256_hex(f"leaf:input:{tid}:{hw_type.width}")
            return _ScalarTerm(tid, hw_type.width)
        if isinstance(hw_type, _StructDef):
            fields = {
                fname: self._bind_input(f"{prefix}_{fname}", ftype, ast_node)
                for fname, ftype, _ in hw_type.fields
            }
            return _StructTerm(hw_type, fields)
        raise ValueError("module input ports cannot be Tables")

    def _bind_state(
        self,
        prefix: str,
        hw_type: _HwType,
        ast_node: ast.AST,
        *,
        init_bits_override: str | None = None,
        init_int: int = 0,
    ) -> _HwTerm:
        if isinstance(hw_type, _ScalarType):
            tid = f"q_{prefix}"
            if init_bits_override is not None:
                bits = init_bits_override[-hw_type.width :].rjust(hw_type.width, "0")
            else:
                masked = init_int & ((1 << hw_type.width) - 1)
                bits = f"{masked:0{hw_type.width}b}"
            self.state_names.append(prefix)
            self.state_committed[prefix] = tid
            self.state_candidate[prefix] = tid
            self.init[prefix] = bits
            self.nodes[tid] = {"op": "state", "width": hw_type.width, "args": []}
            self.spans[tid] = self._span(ast_node)
            self.digests[tid] = _sha256_hex(f"leaf:state:{tid}:{hw_type.width}:{bits}")
            return _ScalarTerm(tid, hw_type.width)
        if isinstance(hw_type, _StructDef):
            fields = {
                fname: self._bind_state(
                    f"{prefix}_{fname}",
                    ftype,
                    ast_node,
                    init_int=fdefault if init_int == 0 else 0,
                )
                for fname, ftype, fdefault in hw_type.fields
            }
            return _StructTerm(hw_type, fields)
        if isinstance(hw_type, _TableDef):
            tid = f"q_{prefix}"
            if init_bits_override is not None:
                bits = init_bits_override[-hw_type.element_width :].rjust(
                    hw_type.element_width, "0"
                )
            else:
                masked = init_int & ((1 << hw_type.element_width) - 1)
                bits = f"{masked:0{hw_type.element_width}b}"
            self.state_names.append(prefix)
            self.state_committed[prefix] = tid
            self.state_candidate[prefix] = tid
            self.tables[prefix] = {
                "size": hw_type.size,
                "index_width": hw_type.index_width,
                "element_width": hw_type.element_width,
                "init_bits": bits,
            }
            self.nodes[tid] = {
                "op": "table_state",
                "width": hw_type.element_width,
                "args": [],
                "size": hw_type.size,
                "index_width": hw_type.index_width,
            }
            self.spans[tid] = self._span(ast_node)
            self.digests[tid] = _sha256_hex(
                f"leaf:table_state:{tid}:{hw_type.element_width}:{hw_type.size}:{bits}"
            )
            return _TableTerm(prefix, hw_type, tid)
        raise AssertionError("unreachable")

    def _pack_hw_to_scalar(
        self, val: _HwTerm | int, hw_type: _HwType, ast_node: ast.AST
    ) -> _ScalarTerm:
        if isinstance(hw_type, _ScalarType):
            return self._coerce_scalar(val, hw_type.width, ast_node)
        if isinstance(hw_type, _StructDef):
            if isinstance(val, int):
                return self._const_term(val, hw_type.packed_width, ast_node)
            if not isinstance(val, _StructTerm) or val.struct_def.name != hw_type.name:
                raise ValueError(f"expected struct {hw_type.name} for packing")
            parts = [
                self._pack_hw_to_scalar(val.fields[fname], ftype, ast_node)
                for fname, ftype, _ in hw_type.fields
            ]
            if len(parts) == 1:
                return parts[0]
            msb_first = list(reversed(parts))
            return self._emit_op(
                "concat",
                hw_type.packed_width,
                [p.term for p in msb_first],
                ast_node,
            )
        raise ValueError("cannot pack Table into scalar Bits")

    def _unpack_scalar_to_hw(
        self, scalar: _ScalarTerm, hw_type: _HwType, ast_node: ast.AST
    ) -> _HwTerm:
        if isinstance(hw_type, _ScalarType):
            return self._coerce_scalar(scalar, hw_type.width, ast_node)
        if isinstance(hw_type, _StructDef):
            fields: dict[str, _HwTerm] = {}
            offset = 0
            for fname, ftype, _ in hw_type.fields:
                fw = (
                    ftype.width
                    if isinstance(ftype, _ScalarType)
                    else (ftype.packed_width if isinstance(ftype, _StructDef) else 0)
                )
                if offset == 0 and fw == scalar.width:
                    sub_s = scalar
                else:
                    sub_s = self._emit_op(
                        "extract",
                        fw,
                        [scalar.term],
                        ast_node,
                        attrs={"low": offset},
                        extra_digest=str(offset),
                    )
                fields[fname] = self._unpack_scalar_to_hw(sub_s, ftype, ast_node)
                offset += fw
            return _StructTerm(hw_type, fields)
        raise ValueError("cannot unpack scalar Bits into Table")

    def _read_state_snapshot(self, prefix: str, hw_type: _HwType) -> _HwTerm:
        if isinstance(hw_type, _ScalarType):
            return _ScalarTerm(self.state_candidate[prefix], hw_type.width)
        if isinstance(hw_type, _StructDef):
            return _StructTerm(
                hw_type,
                {
                    fname: self._read_state_snapshot(f"{prefix}_{fname}", ftype)
                    for fname, ftype, _ in hw_type.fields
                },
            )
        return _TableTerm(prefix, hw_type, self.state_candidate[prefix])

    def _write_state_candidate(
        self, prefix: str, hw_type: _HwType, val: _HwTerm | int, ast_node: ast.AST
    ) -> None:
        if isinstance(hw_type, _ScalarType):
            scalar = self._coerce_scalar(val, hw_type.width, ast_node)
            self.state_candidate[prefix] = scalar.term
            return
        if isinstance(hw_type, _StructDef):
            if isinstance(val, int) and val == 0:
                for fname, ftype, _ in hw_type.fields:
                    self._write_state_candidate(f"{prefix}_{fname}", ftype, 0, ast_node)
                return
            if not isinstance(val, _StructTerm) or val.struct_def.name != hw_type.name:
                raise ValueError(f"expected struct {hw_type.name} for state {prefix}")
            for fname, ftype, _ in hw_type.fields:
                self._write_state_candidate(
                    f"{prefix}_{fname}", ftype, val.fields[fname], ast_node
                )
            return
        if isinstance(hw_type, _TableDef) and isinstance(val, int):
            masked = val & ((1 << hw_type.element_width) - 1)
            bits = f"{masked:0{hw_type.element_width}b}"
            splat = self._emit_op(
                "table_const",
                hw_type.element_width,
                [],
                ast_node,
                attrs={"table": prefix, "size": hw_type.size, "bits": bits},
                extra_digest=f"{prefix}:{hw_type.size}:{bits}",
            )
            self.state_candidate[prefix] = splat.term
            return
        raise ValueError(
            "whole-Table state overwrite requires integer splat or indexed write"
        )

    def _coerce_scalar(
        self, val: _HwTerm | int, width: int, ast_node: ast.AST
    ) -> _ScalarTerm:
        if isinstance(val, int):
            return self._const_term(val, width, ast_node)
        if not isinstance(val, _ScalarTerm):
            raise ValueError("expected scalar Bits expression")
        if val.width == width:
            return val
        if val.width < width:
            return self._emit_op(
                "resize",
                width,
                [val.term],
                ast_node,
                attrs={"mode": "zext"},
                extra_digest="zext",
            )
        return self._emit_op(
            "resize",
            width,
            [val.term],
            ast_node,
            attrs={"mode": "trunc"},
            extra_digest="trunc",
        )

    def _to_bool1(self, val: _HwTerm | int, ast_node: ast.AST) -> _ScalarTerm:
        if isinstance(val, int):
            return self._const_term(1 if val else 0, 1, ast_node)
        if not isinstance(val, _ScalarTerm):
            raise ValueError("condition requires a scalar Bits predicate")
        if val.width == 1:
            return val
        z = self._const_term(0, val.width, ast_node)
        return self._emit_op("ne", 1, [val.term, z.term], ast_node)

    def _select_hw(
        self,
        cond1: _ScalarTerm,
        on_true: _HwTerm | int,
        on_false: _HwTerm | int,
        ast_node: ast.AST,
    ) -> _HwTerm:
        if isinstance(on_true, _StructTerm) and isinstance(on_false, _StructTerm):
            if on_true.struct_def.name != on_false.struct_def.name:
                raise ValueError("mismatched struct types in conditional expression")
            return _StructTerm(
                on_true.struct_def,
                {
                    fname: self._select_hw(
                        cond1, on_true.fields[fname], on_false.fields[fname], ast_node
                    )
                    for fname, _, _ in on_true.struct_def.fields
                },
            )
        if isinstance(on_true, _ScalarTerm) or isinstance(on_false, _ScalarTerm):
            w = (
                on_true.width
                if isinstance(on_true, _ScalarTerm)
                else on_false.width  # type: ignore[union-attr]
            )
            t_s = self._coerce_scalar(on_true, w, ast_node)
            f_s = self._coerce_scalar(on_false, w, ast_node)
            return self._emit_op(
                "select", w, [cond1.term, t_s.term, f_s.term], ast_node
            )
        if isinstance(on_true, int) and isinstance(on_false, int):
            w = max(1, on_true.bit_length(), on_false.bit_length())
            t_s = self._const_term(on_true, w, ast_node)
            f_s = self._const_term(on_false, w, ast_node)
            return self._emit_op(
                "select", w, [cond1.term, t_s.term, f_s.term], ast_node
            )
        raise ValueError("unsupported conditional expression operands")

    def _default_field(
        self, ftype: _HwType, default_val: int, ast_node: ast.AST
    ) -> _HwTerm:
        if isinstance(ftype, _ScalarType):
            return self._const_term(default_val, ftype.width, ast_node)
        if isinstance(ftype, _StructDef):
            return _StructTerm(
                ftype,
                {
                    sub_name: self._default_field(sub_type, sub_def, ast_node)
                    for sub_name, sub_type, sub_def in ftype.fields
                },
            )
        raise ValueError("struct cannot contain Table field")

    def eval_expr(
        self,
        node: ast.AST,
        env: dict[str, _HwTerm | int],
        state_types: dict[str, _HwType],
    ) -> _HwTerm | int | tuple[_HwTerm, ...]:
        if isinstance(node, ast.Constant) and isinstance(node.value, int):
            return int(node.value)
        if isinstance(node, ast.Name):
            if node.id in env:
                return env[node.id]
            if node.id in state_types:
                return self._read_state_snapshot(node.id, state_types[node.id])
            if node.id in self.consts:
                return self.consts[node.id]
            raise ValueError(f"unresolved identifier {node.id!r} at line {node.lineno}")
        if isinstance(node, ast.Attribute):
            base = self.eval_expr(node.value, env, state_types)
            if isinstance(base, _StructTerm) and node.attr in base.fields:
                return base.fields[node.attr]
            raise ValueError(f"unknown struct field .{node.attr} at line {node.lineno}")
        if isinstance(node, ast.UnaryOp):
            operand = self.eval_expr(node.operand, env, state_types)
            if isinstance(node.op, ast.Invert):
                if isinstance(operand, int):
                    return ~operand
                if not isinstance(operand, _ScalarTerm):
                    raise ValueError("~ requires scalar Bits")
                return self._emit_op("not", operand.width, [operand.term], node)
            if isinstance(node.op, ast.Not):
                b = self._to_bool1(operand, node)  # type: ignore[arg-type]
                return self._emit_op("not", 1, [b.term], node)
        if isinstance(node, ast.BoolOp):
            op_code = "and" if isinstance(node.op, ast.And) else "or"
            first_v = self.eval_expr(node.values[0], env, state_types)
            acc = self._to_bool1(first_v, node)  # type: ignore[arg-type]
            for extra in node.values[1:]:
                extra_v = self.eval_expr(extra, env, state_types)
                rhs = self._to_bool1(extra_v, node)  # type: ignore[arg-type]
                acc = self._emit_op(op_code, 1, [acc.term, rhs.term], node)
            return acc
        if isinstance(node, ast.BinOp):
            left = self.eval_expr(node.left, env, state_types)
            right = self.eval_expr(node.right, env, state_types)
            if isinstance(left, int) and isinstance(right, int):
                if isinstance(node.op, ast.Add):
                    return left + right
                if isinstance(node.op, ast.Sub):
                    return left - right
                if isinstance(node.op, ast.Mult):
                    return left * right
                if isinstance(node.op, ast.BitAnd):
                    return left & right
                if isinstance(node.op, ast.BitOr):
                    return left | right
                if isinstance(node.op, ast.BitXor):
                    return left ^ right
                if isinstance(node.op, ast.LShift) and right >= 0:
                    return left << right
                if isinstance(node.op, ast.RShift) and right >= 0:
                    return left >> right
            op_map: dict[type[ast.operator], str] = {
                ast.BitAnd: "and",
                ast.BitOr: "or",
                ast.BitXor: "xor",
                ast.Add: "add",
                ast.Sub: "sub",
                ast.Mult: "mul",
                ast.LShift: "shl",
                ast.RShift: "lshr",
            }
            code = op_map.get(type(node.op))
            if code is None:
                raise ValueError(f"unsupported binary operator at line {node.lineno}")
            if code in ("shl", "lshr"):
                if not isinstance(left, _ScalarTerm):
                    raise ValueError(f"shift lhs requires Bits at line {node.lineno}")
                w = left.width
                if isinstance(right, int):
                    if right < 0:
                        raise ValueError(f"negative shift count at line {node.lineno}")
                    sat = min(right, (1 << w) - 1)
                    r_s = self._const_term(sat, w, node)
                elif isinstance(right, _ScalarTerm):
                    r_s = right
                else:
                    raise ValueError(f"shift rhs requires Bits at line {node.lineno}")
                return self._emit_op(code, w, [left.term, r_s.term], node)
            lw = left.width if isinstance(left, _ScalarTerm) else 0
            rw = right.width if isinstance(right, _ScalarTerm) else 0
            w = max(lw, rw)
            l_s = self._coerce_scalar(left, w, node)  # type: ignore[arg-type]
            r_s = self._coerce_scalar(right, w, node)  # type: ignore[arg-type]
            return self._emit_op(code, w, [l_s.term, r_s.term], node)
        if isinstance(node, ast.Compare) and len(node.ops) == 1:
            left = self.eval_expr(node.left, env, state_types)
            right = self.eval_expr(node.comparators[0], env, state_types)
            w = (
                left.width
                if isinstance(left, _ScalarTerm)
                else right.width  # type: ignore[union-attr]
            )
            l_s = self._coerce_scalar(left, w, node)  # type: ignore[arg-type]
            r_s = self._coerce_scalar(right, w, node)  # type: ignore[arg-type]
            cmp_map: dict[type[ast.cmpop], str] = {
                ast.Eq: "eq",
                ast.NotEq: "ne",
                ast.Lt: "ult",
                ast.LtE: "ule",
                ast.Gt: "ugt",
                ast.GtE: "uge",
            }
            pred = cmp_map.get(type(node.ops[0]))
            if pred is None:
                raise ValueError(f"unsupported comparison at line {node.lineno}")
            return self._emit_op(pred, 1, [l_s.term, r_s.term], node)
        if isinstance(node, ast.IfExp):
            raw_cond = self.eval_expr(node.test, env, state_types)
            cond = self._to_bool1(raw_cond, node)  # type: ignore[arg-type]
            on_t = self.eval_expr(node.body, env, state_types)
            on_f = self.eval_expr(node.orelse, env, state_types)
            return self._select_hw(cond, on_t, on_f, node)  # type: ignore[arg-type]
        if isinstance(node, ast.Subscript):
            base = self.eval_expr(node.value, env, state_types)
            if isinstance(base, _TableTerm):
                idx_val = self.eval_expr(node.slice, env, state_types)
                idx_s = self._coerce_scalar(
                    idx_val, base.table_def.index_width, node  # type: ignore[arg-type]
                )
                read_s = self._emit_op(
                    "table_read",
                    base.table_def.element_width,
                    [base.term, idx_s.term],
                    node,
                )
                if base.table_def.element_struct is not None:
                    return self._unpack_scalar_to_hw(
                        read_s, base.table_def.element_struct, node
                    )
                return read_s
            if isinstance(base, _ScalarTerm) and isinstance(node.slice, ast.Slice):
                low = (
                    self._eval_static_int(node.slice.lower)
                    if node.slice.lower is not None
                    else 0
                )
                high = (
                    self._eval_static_int(node.slice.upper)
                    if node.slice.upper is not None
                    else base.width
                )
                if low < 0 or high <= low or high > base.width:
                    raise ValueError(f"invalid bit slice [{low}:{high}]")
                return self._emit_op(
                    "extract",
                    high - low,
                    [base.term],
                    node,
                    attrs={"low": low},
                    extra_digest=str(low),
                )
            if isinstance(base, _ScalarTerm):
                bit_idx = self._eval_static_int(node.slice)
                return self._emit_op(
                    "extract",
                    1,
                    [base.term],
                    node,
                    attrs={"low": bit_idx},
                    extra_digest=str(bit_idx),
                )
        if isinstance(node, ast.Call):
            callee = (
                node.func.attr
                if isinstance(node.func, ast.Attribute)
                else (node.func.id if isinstance(node.func, ast.Name) else "")
            )
            if callee == "four_state":
                if (
                    len(node.args) != 1
                    or not isinstance(node.args[0], ast.Constant)
                    or not isinstance(node.args[0].value, str)
                ):
                    raise ValueError("ac.four_state requires a string bit pattern")
                pat = node.args[0].value.replace("_", "").lower()
                if not pat or any(ch not in "01xz" for ch in pat):
                    raise ValueError(f"invalid ac.four_state literal {pat!r}")
                return self._emit_op(
                    "const",
                    len(pat),
                    [],
                    node,
                    attrs={"bits": pat},
                    extra_digest=pat,
                )
            if callee == "case_eq":
                if len(node.args) != 2:
                    raise ValueError("ac.case_eq requires two arguments")
                lhs_v = self.eval_expr(node.args[0], env, state_types)
                rhs_v = self.eval_expr(node.args[1], env, state_types)
                lw = lhs_v.width if isinstance(lhs_v, _ScalarTerm) else 0
                rw = rhs_v.width if isinstance(rhs_v, _ScalarTerm) else 0
                w = max(1, lw, rw)
                l_s = self._coerce_scalar(lhs_v, w, node)  # type: ignore[arg-type]
                r_s = self._coerce_scalar(rhs_v, w, node)  # type: ignore[arg-type]
                return self._emit_op("case_eq", 1, [l_s.term, r_s.term], node)
            if callee == "is_known":
                if len(node.args) != 1:
                    raise ValueError("ac.is_known requires one argument")
                opnd = self.eval_expr(node.args[0], env, state_types)
                if isinstance(opnd, _StructTerm):
                    s_op = self._pack_hw_to_scalar(opnd, opnd.struct_def, node)
                else:
                    w_op = opnd.width if isinstance(opnd, _ScalarTerm) else 1
                    s_op = self._coerce_scalar(opnd, w_op, node)  # type: ignore[arg-type]
                return self._emit_op("is_known", 1, [s_op.term], node)
            if callee == "concat":
                parts = [self.eval_expr(arg, env, state_types) for arg in node.args]
                scalars: list[_ScalarTerm] = []
                for item in parts:
                    if not isinstance(item, _ScalarTerm):
                        raise ValueError("ac.concat requires scalar Bits arguments")
                    scalars.append(item)
                if len(scalars) == 1:
                    return scalars[0]
                total_w = sum(s.width for s in scalars)
                return self._emit_op("concat", total_w, [s.term for s in scalars], node)
            if callee in self.structs:
                sdef = self.structs[callee]
                fields: dict[str, _HwTerm] = {}
                field_map = {fn: (ft, fd) for fn, ft, fd in sdef.fields}
                for idx, pos_arg in enumerate(node.args):
                    fname, ftype, _ = sdef.fields[idx]
                    raw_v = self.eval_expr(pos_arg, env, state_types)
                    fields[fname] = (
                        self._coerce_scalar(raw_v, ftype.width, node)  # type: ignore[arg-type]
                        if isinstance(ftype, _ScalarType)
                        else raw_v  # type: ignore[assignment]
                    )
                for kw in node.keywords:
                    assert kw.arg is not None
                    ftype, _ = field_map[kw.arg]
                    raw_v = self.eval_expr(kw.value, env, state_types)
                    fields[kw.arg] = (
                        self._coerce_scalar(raw_v, ftype.width, node)  # type: ignore[arg-type]
                        if isinstance(ftype, _ScalarType)
                        else raw_v  # type: ignore[assignment]
                    )
                for fname, ftype, fdefault in sdef.fields:
                    if fname not in fields:
                        fields[fname] = self._default_field(ftype, fdefault, node)
                return _StructTerm(sdef, fields)
            if callee in self.methods:
                mfn = self.methods[callee]
                m_env: dict[str, _HwTerm | int] = dict(getattr(self, "module_env", {}))
                for idx, pos_arg in enumerate(node.args):
                    p = mfn.args.args[idx]
                    p_val = self.eval_expr(pos_arg, env, state_types)
                    if p.annotation is not None:
                        pt = self.resolve_type(p.annotation)
                        if isinstance(pt, _ScalarType):
                            p_val = self._coerce_scalar(p_val, pt.width, node)  # type: ignore[arg-type]
                    m_env[p.arg] = p_val  # type: ignore[assignment]
                param_by_name = {p.arg: p for p in mfn.args.args}
                for kw in node.keywords:
                    assert kw.arg is not None
                    p = param_by_name[kw.arg]
                    p_val = self.eval_expr(kw.value, env, state_types)
                    if p.annotation is not None:
                        pt = self.resolve_type(p.annotation)
                        if isinstance(pt, _ScalarType):
                            p_val = self._coerce_scalar(p_val, pt.width, node)  # type: ignore[arg-type]
                    m_env[kw.arg] = p_val  # type: ignore[assignment]
                _, new_cand, m_ret = _exec_rule_block(
                    self, mfn.body, m_env, self.state_candidate, state_types
                )
                self.state_candidate = dict(new_cand)
                return () if m_ret is None else m_ret  # type: ignore[return-value]
        if isinstance(node, ast.Tuple):
            return tuple(
                self.eval_expr(elt, env, state_types)  # type: ignore[misc]
                for elt in node.elts
            )
        lineno = getattr(node, "lineno", 0)
        raise ValueError(
            f"unsupported expression in @ac.module capture at line {lineno}"
        )

    def _flatten_outputs(self, prefix: str, val: object, ast_node: ast.AST) -> None:
        if isinstance(val, _ScalarTerm):
            self.outputs[prefix] = val.term
            return
        if isinstance(val, int):
            c = self._const_term(val, max(1, val.bit_length()), ast_node)
            self.outputs[prefix] = c.term
            return
        if isinstance(val, _StructTerm):
            for fname, _, _ in val.struct_def.fields:
                sub_name = f"{prefix}_{fname}" if prefix else fname
                self._flatten_outputs(sub_name, val.fields[fname], ast_node)
            return
        if isinstance(val, tuple):
            for idx, item in enumerate(val):
                self._flatten_outputs(f"out{idx}", item, ast_node)
            return
        raise ValueError("unsupported Rule return value")

    def finalize(self, *, four_state: bool = False) -> GfirStepGraph:
        for st in self.state_names:
            self.next_map[st] = self.state_candidate[st]

        cones: dict[str, str] = {}
        for st, nxt in sorted(self.next_map.items()):
            cones[f"state:{st}"] = self.digests.get(nxt, _sha256_hex(nxt))
        for out_k, out_t in sorted(self.outputs.items()):
            cones[f"output:{out_k}"] = self.digests.get(out_t, _sha256_hex(out_t))
        mode_tag = "mode:4state|" if four_state else "mode:2state|"
        root_seed = mode_tag + "|".join(f"{k}={v}" for k, v in sorted(cones.items()))
        subgraph_digest = _sha256_hex(root_seed)
        transitive_digests = _compute_transitive_cone_digests(
            nodes=self.nodes,
            tables=self.tables,
            init=self.init,
            next_map=self.next_map,
            outputs=self.outputs,
            cone_digests=cones,
            four_state=four_state,
        )

        # Indexed state groups (same prefix*suffix convention as gfir-smt.cpp).
        raw_groups: dict[str, list[tuple[int, str]]] = {}
        for sname in self.state_names:
            if sname in self.tables:
                continue
            idx = 0
            while idx < len(sname) and not sname[idx].isdigit():
                idx += 1
            if 0 < idx < len(sname):
                end = idx
                while end < len(sname) and sname[end].isdigit():
                    end += 1
                pattern = f"{sname[:idx]}*{sname[end:]}"
                raw_groups.setdefault(pattern, []).append((int(sname[idx:end]), sname))
        state_groups = {
            pat: tuple(name for _, name in sorted(members))
            for pat, members in sorted(raw_groups.items())
            if len(members) >= 2
        }

        changed = True
        while changed:
            changed = False
            for res, on_t, on_f in self.select_edges:
                if res in self.interpreted:
                    for arm in (on_t, on_f):
                        if arm not in self.interpreted:
                            self.interpreted.add(arm)
                            changed = True
            for st, nxt in self.next_map.items():
                if (
                    self.state_committed[st] in self.interpreted
                    and nxt not in self.interpreted
                ):
                    self.interpreted.add(nxt)
                    changed = True

        changed = True
        while changed:
            changed = False
            for res, opnds in self.bitwise_edges:
                if res in self.cross_bit:
                    for opnd in opnds:
                        if opnd not in self.cross_bit:
                            self.cross_bit.add(opnd)
                            changed = True
            for st, nxt in self.next_map.items():
                if (
                    self.state_committed[st] in self.cross_bit
                    and nxt not in self.cross_bit
                ):
                    self.cross_bit.add(nxt)
                    changed = True

        payload_only = tuple(
            sorted(
                name for name in self.input_names if f"i_{name}" not in self.interpreted
            )
        )
        bit_slice_sym = tuple(
            sorted(
                name for name in self.input_names if f"i_{name}" not in self.cross_bit
            )
        )
        return GfirStepGraph(
            nodes=self.nodes,
            tables=self.tables,
            fifos=(),
            init=self.init,
            next_map=self.next_map,
            outputs=self.outputs,
            order=tuple(self.order),
            state_groups=state_groups,
            payload_only_inputs=payload_only,
            bit_slice_symmetric_inputs=bit_slice_sym,
            subgraph_digest=subgraph_digest,
            cone_digests=cones,
            transitive_cone_digests=transitive_digests,
            source_spans=self.spans,
            contracts=dict(self.contracts),
            four_state=four_state,
        )


_ALLOWED_CONTRACT_KEYS = frozenset(
    {
        "ndf_implements",
        "ndf_verifies",
        "ndf_options",
        "rewrite_policy",
        "assumes",
        "ensures",
        "invariants",
        "notes",
    }
)
_ALLOWED_REWRITE_POLICIES = frozenset({"forbid", "lockstep", "elastic"})


def _extract_decorator_contract(
    fn: ast.FunctionDef,
) -> tuple[str, dict[str, object] | None]:
    kind = ""
    contract_dict: dict[str, object] | None = None
    for dec in fn.decorator_list:
        target = dec.func if isinstance(dec, ast.Call) else dec
        dname = (
            target.attr
            if isinstance(target, ast.Attribute)
            else (target.id if isinstance(target, ast.Name) else "")
        )
        if dname in ("module", "rule", "method"):
            kind = dname
            if isinstance(dec, ast.Call):
                for kw in dec.keywords:
                    if kw.arg == "contract":
                        if (
                            isinstance(kw.value, ast.Constant)
                            and kw.value.value is None
                        ):
                            continue
                        try:
                            parsed = ast.literal_eval(kw.value)
                        except (ValueError, SyntaxError) as exc:
                            raise ValueError(
                                f"contract on {fn.name} at line {fn.lineno} must be a pure literal dict"
                            ) from exc
                        if not isinstance(parsed, dict):
                            raise ValueError(
                                f"contract on {fn.name} at line {fn.lineno} must be a dict"
                            )
                        unknown = set(parsed) - _ALLOWED_CONTRACT_KEYS
                        if unknown:
                            raise ValueError(
                                f"unsupported contract keys {sorted(unknown)} on {fn.name} at line {fn.lineno}"
                            )
                        normalized: dict[str, object] = {
                            "line": fn.lineno,
                            "symbol": fn.name,
                        }
                        for key, val in parsed.items():
                            if key == "rewrite_policy":
                                if val not in _ALLOWED_REWRITE_POLICIES:
                                    raise ValueError(
                                        f"invalid rewrite_policy {val!r} on {fn.name} at line {fn.lineno}"
                                    )
                                normalized[key] = val
                            elif key in (
                                "ndf_implements",
                                "ndf_verifies",
                                "ndf_options",
                            ):
                                if isinstance(val, str):
                                    items = [val]
                                elif isinstance(val, list | tuple) and all(
                                    isinstance(x, str) and x for x in val
                                ):
                                    items = list(val)
                                else:
                                    raise ValueError(
                                        f"{key} on {fn.name} at line {fn.lineno} must be a string or list of strings"
                                    )
                                normalized[key] = items
                            else:
                                normalized[key] = val
                        contract_dict = normalized
    return kind, contract_dict


def _collect_declarations(
    file_path: Path,
    source_root: Path,
    structs: dict[str, _StructDef],
    consts: dict[str, int],
    visited: set[Path],
) -> _CapturedSourceFile:
    resolved = file_path.resolve(strict=True)
    captured = _capture_source_file(resolved, source_root=source_root)
    if resolved in visited:
        return captured
    visited.add(resolved)

    for stmt in captured.syntax.body:
        if (
            isinstance(stmt, ast.ImportFrom)
            and stmt.module
            and stmt.module != "pycircuit"
        ):
            rel_mod = stmt.module.replace(".", "/") + ".py"
            candidates = [resolved.parent / rel_mod, source_root / rel_mod]
            for cand in candidates:
                if cand.is_file() and cand.resolve().is_relative_to(source_root):
                    _collect_declarations(cand, source_root, structs, consts, visited)
                    break
        elif isinstance(stmt, ast.Assign) and len(stmt.targets) == 1:
            tgt = stmt.targets[0]
            if isinstance(tgt, ast.Name):
                try:
                    tmp = _AstGraphBuilder(captured, structs, consts)
                    consts[tgt.id] = tmp._eval_static_int(stmt.value)
                except ValueError:
                    pass
        elif isinstance(stmt, ast.ClassDef):
            tmp = _AstGraphBuilder(captured, structs, consts)
            fields: list[tuple[str, _HwType, int]] = []
            for item in stmt.body:
                if isinstance(item, ast.AnnAssign) and isinstance(
                    item.target, ast.Name
                ):
                    default_int = (
                        tmp._eval_static_int(item.value)
                        if item.value is not None
                        else 0
                    )
                    fields.append(
                        (
                            item.target.id,
                            tmp.resolve_type(item.annotation),
                            default_int,
                        )
                    )
            if fields:
                structs[stmt.name] = _StructDef(stmt.name, tuple(fields))
    return captured


def _exec_rule_block(
    builder: _AstGraphBuilder,
    stmts: Sequence[ast.stmt],
    env_in: Mapping[str, _HwTerm | int],
    cand_in: Mapping[str, str],
    state_types: dict[str, _HwType],
) -> tuple[dict[str, _HwTerm | int], dict[str, str], object | None]:
    curr_env = dict(env_in)
    curr_cand = dict(cand_in)
    ret_val: object | None = None

    for stmt in stmts:
        if ret_val is not None:
            raise ValueError(
                f"unreachable statement after return at line {stmt.lineno}"
            )
        builder.state_candidate = dict(curr_cand)
        if isinstance(stmt, ast.Pass):
            continue
        if isinstance(stmt, ast.Expr):
            if isinstance(stmt.value, ast.Constant) and isinstance(
                stmt.value.value, str
            ):
                continue
            if isinstance(stmt.value, ast.Call):
                _ = builder.eval_expr(stmt.value, curr_env, state_types)
                curr_cand = dict(builder.state_candidate)
                continue
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1:
            tgt = stmt.targets[0]
            val = builder.eval_expr(stmt.value, curr_env, state_types)
            curr_cand = dict(builder.state_candidate)
            if isinstance(tgt, ast.Name):
                if tgt.id in state_types:
                    builder._write_state_candidate(
                        tgt.id,
                        state_types[tgt.id],
                        val,  # type: ignore[arg-type]
                        stmt,
                    )
                    curr_cand = dict(builder.state_candidate)
                else:
                    curr_env[tgt.id] = val  # type: ignore[assignment]
            elif isinstance(tgt, ast.Attribute) and isinstance(tgt.value, ast.Name):
                base_obj = curr_env.get(tgt.value.id)
                if not isinstance(base_obj, _StructTerm):
                    raise ValueError(
                        f"field assignment requires local Struct variable at line {stmt.lineno}"
                    )
                field_map = {fn: ft for fn, ft, _ in base_obj.struct_def.fields}
                if tgt.attr not in field_map:
                    raise ValueError(
                        f"unknown field .{tgt.attr} on {base_obj.struct_def.name}"
                    )
                ftype = field_map[tgt.attr]
                new_fval = (
                    builder._coerce_scalar(val, ftype.width, stmt)  # type: ignore[arg-type]
                    if isinstance(ftype, _ScalarType)
                    else val
                )
                updated_fields = dict(base_obj.fields)
                updated_fields[tgt.attr] = new_fval  # type: ignore[assignment]
                curr_env[tgt.value.id] = _StructTerm(
                    base_obj.struct_def, updated_fields
                )
            elif isinstance(tgt, ast.Subscript) and isinstance(tgt.value, ast.Name):
                tbl_name = tgt.value.id
                tbl_type = state_types.get(tbl_name)
                if not isinstance(tbl_type, _TableDef):
                    raise ValueError(
                        f"indexed assignment requires Table state: {tbl_name}"
                    )
                idx_val = builder.eval_expr(tgt.slice, curr_env, state_types)
                curr_cand = dict(builder.state_candidate)
                idx_s = builder._coerce_scalar(
                    idx_val,  # type: ignore[arg-type]
                    tbl_type.index_width,
                    stmt,
                )
                elem_hw_type: _HwType = (
                    tbl_type.element_struct
                    if tbl_type.element_struct is not None
                    else _ScalarType(tbl_type.element_width)
                )
                val_s = builder._pack_hw_to_scalar(
                    val,  # type: ignore[arg-type]
                    elem_hw_type,
                    stmt,
                )
                store_term = builder._emit_op(
                    "table_store",
                    tbl_type.element_width,
                    [curr_cand[tbl_name], idx_s.term, val_s.term],
                    stmt,
                    attrs={"table": tbl_name, "size": tbl_type.size},
                    extra_digest=str(tbl_type.size),
                )
                curr_cand[tbl_name] = store_term.term
            else:
                raise ValueError(f"unsupported assignment target at line {stmt.lineno}")
        elif (
            isinstance(stmt, ast.AnnAssign)
            and isinstance(stmt.target, ast.Name)
            and stmt.value is not None
        ):
            ann_t = builder.resolve_type(stmt.annotation)
            val = builder.eval_expr(stmt.value, curr_env, state_types)
            curr_cand = dict(builder.state_candidate)
            if isinstance(ann_t, _ScalarType):
                curr_env[stmt.target.id] = builder._coerce_scalar(
                    val,  # type: ignore[arg-type]
                    ann_t.width,
                    stmt,
                )
            else:
                curr_env[stmt.target.id] = val  # type: ignore[assignment]
        elif isinstance(stmt, ast.If):
            raw_test = builder.eval_expr(stmt.test, curr_env, state_types)
            curr_cand = dict(builder.state_candidate)
            cond = builder._to_bool1(raw_test, stmt)  # type: ignore[arg-type]
            then_env, then_cand, then_ret = _exec_rule_block(
                builder, stmt.body, curr_env, curr_cand, state_types
            )
            if stmt.orelse:
                else_env, else_cand, else_ret = _exec_rule_block(
                    builder, stmt.orelse, curr_env, curr_cand, state_types
                )
            else:
                else_env = dict(curr_env)
                else_cand = dict(curr_cand)
                else_ret = None
            if (then_ret is None) != (else_ret is None):
                raise ValueError(
                    f"conditional return must cover both branches at line {stmt.lineno}"
                )
            if then_ret is not None and else_ret is not None:
                if isinstance(then_ret, tuple) and isinstance(else_ret, tuple):
                    if len(then_ret) != len(else_ret):
                        raise ValueError("mismatched tuple return arity in if/else")
                    ret_val = tuple(
                        builder._select_hw(cond, t_i, f_i, stmt)
                        for t_i, f_i in zip(then_ret, else_ret, strict=True)
                    )
                else:
                    ret_val = builder._select_hw(
                        cond,
                        then_ret,  # type: ignore[arg-type]
                        else_ret,  # type: ignore[arg-type]
                        stmt,
                    )
            merged_cand: dict[str, str] = {}
            for st_key, t_term in then_cand.items():
                f_term = else_cand[st_key]
                if t_term == f_term:
                    merged_cand[st_key] = t_term
                elif st_key in builder.tables:
                    raw_ew: Any = builder.tables[st_key]["element_width"]
                    merged_cand[st_key] = builder._emit_op(
                        "table_select",
                        int(raw_ew),
                        [cond.term, t_term, f_term],
                        stmt,
                    ).term
                else:
                    q_node = builder.nodes[builder.state_committed[st_key]]
                    raw_sw: Any = q_node["width"]
                    merged_cand[st_key] = builder._emit_op(
                        "select",
                        int(raw_sw),
                        [cond.term, t_term, f_term],
                        stmt,
                    ).term
            curr_cand = merged_cand

            merged_env = dict(curr_env)
            for k in set(then_env).intersection(else_env):
                tv = then_env[k]
                fv = else_env[k]
                if tv is fv or (
                    isinstance(tv, int) and isinstance(fv, int) and tv == fv
                ):
                    merged_env[k] = tv
                else:
                    merged_env[k] = builder._select_hw(cond, tv, fv, stmt)
            curr_env = merged_env
        elif isinstance(stmt, ast.Return):
            ret_val = (
                builder.eval_expr(stmt.value, curr_env, state_types)
                if stmt.value is not None
                else ()
            )
            curr_cand = dict(builder.state_candidate)
        else:
            raise ValueError(
                f"unsupported statement {type(stmt).__name__} in @ac.rule capture "
                f"at line {stmt.lineno}"
            )

    builder.state_candidate = dict(curr_cand)
    return curr_env, curr_cand, ret_val


def _is_table_constructor_call(node: ast.AST) -> ast.Subscript | None:
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Subscript):
        base = node.func.value
        bname = (
            base.attr
            if isinstance(base, ast.Attribute)
            else (base.id if isinstance(base, ast.Name) else "")
        )
        if bname == "table":
            return node.func
    return None


def _is_queue_constructor_call(node: ast.AST) -> ast.Subscript | None:
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Subscript):
        base = node.func.value
        bname = (
            base.attr
            if isinstance(base, ast.Attribute)
            else (base.id if isinstance(base, ast.Name) else "")
        )
        if bname == "queue":
            return node.func
    return None


def _lower_module_queue(
    builder: _AstGraphBuilder,
    qname: str,
    call_node: ast.Call,
    sub_node: ast.Subscript,
    env: dict[str, _HwTerm | int],
    state_types: dict[str, _HwType],
) -> tuple[_StructTerm, Callable[[], None]]:
    elem_t = builder.resolve_type(sub_node.slice)
    if isinstance(elem_t, _ScalarType):
        elem_w = elem_t.width
        elem_struct: _StructDef | None = None
    elif isinstance(elem_t, _StructDef):
        elem_w = elem_t.packed_width
        elem_struct = elem_t
    else:
        raise ValueError("ac.queue element must be scalar Bits or Struct")

    kw_map = {kw.arg: kw.value for kw in call_node.keywords if kw.arg is not None}
    depth = builder._eval_static_int(kw_map["depth"])
    ready_policy = "local_occupancy"
    if "ready_policy" in kw_map and isinstance(kw_map["ready_policy"], ast.Constant):
        ready_policy = str(kw_map["ready_policy"].value)

    in_valid = builder._to_bool1(
        builder.eval_expr(kw_map["in_valid"], env, state_types),  # type: ignore[arg-type]
        call_node,
    )
    in_data_raw = builder.eval_expr(kw_map["in_data"], env, state_types)
    in_data_packed = builder._pack_hw_to_scalar(
        in_data_raw,  # type: ignore[arg-type]
        elem_t,
        call_node,
    )
    out_ready = builder._to_bool1(
        builder.eval_expr(kw_map["out_ready"], env, state_types),  # type: ignore[arg-type]
        call_node,
    )

    tbl_def = _TableDef(element_width=elem_w, size=depth, element_struct=elem_struct)
    idx_w = tbl_def.index_width
    cnt_w = max(1, depth.bit_length())
    mem_name = f"__q_{qname}_mem"
    head_name = f"__q_{qname}_head"
    tail_name = f"__q_{qname}_tail"
    cnt_name = f"__q_{qname}_count"

    state_types[mem_name] = tbl_def
    state_types[head_name] = _ScalarType(idx_w)
    state_types[tail_name] = _ScalarType(idx_w)
    state_types[cnt_name] = _ScalarType(cnt_w)
    mem_term = builder._bind_state(mem_name, tbl_def, call_node)
    head_term = builder._bind_state(head_name, _ScalarType(idx_w), call_node)
    tail_term = builder._bind_state(tail_name, _ScalarType(idx_w), call_node)
    cnt_term = builder._bind_state(cnt_name, _ScalarType(cnt_w), call_node)
    assert isinstance(mem_term, _TableTerm)
    assert isinstance(head_term, _ScalarTerm)
    assert isinstance(tail_term, _ScalarTerm)
    assert isinstance(cnt_term, _ScalarTerm)

    zero_cnt = builder._const_term(0, cnt_w, call_node)
    depth_cnt = builder._const_term(depth, cnt_w, call_node)
    q_valid = builder._emit_op("ne", 1, [cnt_term.term, zero_cnt.term], call_node)
    not_full = builder._emit_op("ult", 1, [cnt_term.term, depth_cnt.term], call_node)
    q_ready = (
        builder._emit_op("or", 1, [not_full.term, out_ready.term], call_node)
        if ready_policy == "combinational"
        else not_full
    )
    raw_head_elem = builder._emit_op(
        "table_read", elem_w, [mem_term.term, head_term.term], call_node
    )
    q_data = builder._unpack_scalar_to_hw(raw_head_elem, elem_t, call_node)

    view_def = _StructDef(
        f"__QueueView_{qname}",
        (
            ("valid", _ScalarType(1), 0),
            ("ready", _ScalarType(1), 0),
            ("data", elem_t, 0),
        ),
    )
    view_term = _StructTerm(
        view_def, {"valid": q_valid, "ready": q_ready, "data": q_data}
    )

    def _commit_queue_transition() -> None:
        pop = builder._emit_op("and", 1, [q_valid.term, out_ready.term], call_node)
        push = builder._emit_op("and", 1, [in_valid.term, q_ready.term], call_node)
        stored = builder._emit_op(
            "table_store",
            elem_w,
            [mem_term.term, tail_term.term, in_data_packed.term],
            call_node,
            attrs={"table": mem_name, "size": depth},
            extra_digest=str(depth),
        )
        next_mem = builder._emit_op(
            "table_select", elem_w, [push.term, stored.term, mem_term.term], call_node
        )
        last_idx = builder._const_term(depth - 1, idx_w, call_node)
        zero_idx = builder._const_term(0, idx_w, call_node)
        one_idx = builder._const_term(1, idx_w, call_node)

        head_at_end = builder._emit_op(
            "eq", 1, [head_term.term, last_idx.term], call_node
        )
        head_inc = builder._emit_op(
            "select",
            idx_w,
            [
                head_at_end.term,
                zero_idx.term,
                builder._emit_op(
                    "add", idx_w, [head_term.term, one_idx.term], call_node
                ).term,
            ],
            call_node,
        )
        next_head = builder._emit_op(
            "select", idx_w, [pop.term, head_inc.term, head_term.term], call_node
        )

        tail_at_end = builder._emit_op(
            "eq", 1, [tail_term.term, last_idx.term], call_node
        )
        tail_inc = builder._emit_op(
            "select",
            idx_w,
            [
                tail_at_end.term,
                zero_idx.term,
                builder._emit_op(
                    "add", idx_w, [tail_term.term, one_idx.term], call_node
                ).term,
            ],
            call_node,
        )
        next_tail = builder._emit_op(
            "select", idx_w, [push.term, tail_inc.term, tail_term.term], call_node
        )

        one_cnt = builder._const_term(1, cnt_w, call_node)
        not_pop = builder._emit_op("not", 1, [pop.term], call_node)
        not_push = builder._emit_op("not", 1, [push.term], call_node)
        push_only = builder._emit_op("and", 1, [push.term, not_pop.term], call_node)
        pop_only = builder._emit_op("and", 1, [not_push.term, pop.term], call_node)
        cnt_plus = builder._emit_op(
            "add", cnt_w, [cnt_term.term, one_cnt.term], call_node
        )
        cnt_minus = builder._emit_op(
            "sub", cnt_w, [cnt_term.term, one_cnt.term], call_node
        )
        next_cnt = builder._emit_op(
            "select",
            cnt_w,
            [
                push_only.term,
                cnt_plus.term,
                builder._emit_op(
                    "select",
                    cnt_w,
                    [pop_only.term, cnt_minus.term, cnt_term.term],
                    call_node,
                ).term,
            ],
            call_node,
        )
        builder.state_candidate[mem_name] = next_mem.term
        builder.state_candidate[head_name] = next_head.term
        builder.state_candidate[tail_name] = next_tail.term
        builder.state_candidate[cnt_name] = next_cnt.term

    return view_term, _commit_queue_transition


def extract_module_step_graph(
    source_path: str | Path,
    *,
    module_name: str | None = None,
    source_root: str | Path | None = None,
    const_overrides: Mapping[str, int] | None = None,
    four_state: bool = False,
) -> GfirStepGraph:
    """Capture a real ``@ac.module`` Python source file into a ``GfirStepGraph``."""

    target_file = Path(source_path).resolve(strict=True)
    root = (
        Path(source_root).resolve(strict=True)
        if source_root is not None
        else target_file.parent
    )
    structs: dict[str, _StructDef] = {}
    consts: dict[str, int] = dict(const_overrides or {})
    captured = _collect_declarations(target_file, root, structs, consts, set())
    if const_overrides:
        consts.update(const_overrides)

    mod_funcs = [
        stmt
        for stmt in captured.syntax.body
        if isinstance(stmt, ast.FunctionDef)
        and (module_name is None or stmt.name == module_name)
    ]
    if not mod_funcs:
        raise ValueError(f"no @ac.module function found in {target_file}")
    mod_fn = mod_funcs[0]

    builder = _AstGraphBuilder(captured, structs, consts)
    _, mod_contract = _extract_decorator_contract(mod_fn)
    if mod_contract is not None:
        builder.contracts["module"] = mod_contract

    env: dict[str, _HwTerm | int] = {}
    for arg in mod_fn.args.args:
        if arg.annotation is None:
            raise ValueError(f"missing type annotation on port {arg.arg!r}")
        port_type = builder.resolve_type(arg.annotation)
        env[arg.arg] = builder._bind_input(arg.arg, port_type, arg)

    state_types: dict[str, _HwType] = {}
    rule_fns: list[ast.FunctionDef] = []
    queue_commits: list[Callable[[], None]] = []
    mod_ret_stmt: ast.Return | None = None
    for stmt in mod_fn.body:
        if (
            isinstance(stmt, ast.Expr)
            and isinstance(stmt.value, ast.Constant)
            and isinstance(stmt.value.value, str)
        ):
            continue
        if isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
            st_name = stmt.target.id
            st_type = builder.resolve_type(stmt.annotation)
            init_bits_override: str | None = None
            init_int = 0
            if stmt.value is not None:
                if (
                    isinstance(stmt.value, ast.Call)
                    and (
                        (
                            isinstance(stmt.value.func, ast.Attribute)
                            and stmt.value.func.attr == "four_state"
                        )
                        or (
                            isinstance(stmt.value.func, ast.Name)
                            and stmt.value.func.id == "four_state"
                        )
                    )
                    and len(stmt.value.args) == 1
                    and isinstance(stmt.value.args[0], ast.Constant)
                    and isinstance(stmt.value.args[0].value, str)
                ):
                    init_bits_override = (
                        stmt.value.args[0].value.replace("_", "").lower()
                    )
                else:
                    try:
                        init_int = builder._eval_static_int(stmt.value)
                    except ValueError:
                        init_int = 0
            state_types[st_name] = st_type
            builder._bind_state(
                st_name,
                st_type,
                stmt,
                init_bits_override=init_bits_override,
                init_int=init_int,
            )
        elif isinstance(stmt, ast.Assign) and len(stmt.targets) == 1:
            tgt = stmt.targets[0]
            if not isinstance(tgt, ast.Name) or tgt.id in state_types:
                raise ValueError(
                    f"unsupported module-level assignment at line {stmt.lineno}"
                )
            tbl_sub = _is_table_constructor_call(stmt.value)
            q_sub = _is_queue_constructor_call(stmt.value)
            if tbl_sub is not None and isinstance(stmt.value, ast.Call):
                st_type = builder.resolve_type(tbl_sub)
                init_int = 0
                for kw in stmt.value.keywords:
                    if kw.arg == "init":
                        init_int = builder._eval_static_int(kw.value)
                state_types[tgt.id] = st_type
                builder._bind_state(tgt.id, st_type, stmt, init_int=init_int)
            elif q_sub is not None and isinstance(stmt.value, ast.Call):
                q_view, q_commit = _lower_module_queue(
                    builder, tgt.id, stmt.value, q_sub, env, state_types
                )
                env[tgt.id] = q_view
                queue_commits.append(q_commit)
            else:
                val = builder.eval_expr(stmt.value, env, state_types)
                env[tgt.id] = val  # type: ignore[assignment]
        elif isinstance(stmt, ast.FunctionDef):
            fn_kind, fn_contract = _extract_decorator_contract(stmt)
            if fn_kind == "method":
                builder.methods[stmt.name] = stmt
                if fn_contract is not None:
                    builder.contracts[f"method:{stmt.name}"] = fn_contract
            else:
                rule_fns.append(stmt)
                if fn_contract is not None:
                    builder.contracts[f"rule:{stmt.name}"] = fn_contract
        elif isinstance(stmt, ast.Return):
            mod_ret_stmt = stmt
        else:
            raise ValueError(
                f"unsupported statement {type(stmt).__name__} in @ac.module "
                f"at line {stmt.lineno}"
            )

    if not rule_fns and not queue_commits:
        raise ValueError(f"module {mod_fn.name} defines no @ac.rule transaction")

    builder.module_env = dict(env)  # type: ignore[attr-defined]
    last_rule_ret: object | None = None
    last_rule_fn: ast.FunctionDef | None = None
    for rfn in rule_fns:
        _, _, r_ret = _exec_rule_block(
            builder, rfn.body, env, builder.state_candidate, state_types
        )
        if r_ret is not None and r_ret != ():
            last_rule_ret = r_ret
            last_rule_fn = rfn

    for q_commit in queue_commits:
        q_commit()

    rule_names = {rfn.name for rfn in rule_fns}
    if last_rule_ret is not None and last_rule_fn is not None:
        prefix = "" if isinstance(last_rule_ret, _StructTerm | tuple) else "result"
        builder._flatten_outputs(prefix, last_rule_ret, last_rule_fn)
    elif (
        mod_ret_stmt is not None
        and mod_ret_stmt.value is not None
        and not (
            isinstance(mod_ret_stmt.value, ast.Name)
            and mod_ret_stmt.value.id in rule_names
        )
    ):
        # Module-level combinational output evaluated against committed state snapshot.
        saved_cand = dict(builder.state_candidate)
        builder.state_candidate = dict(builder.state_committed)
        mod_out = builder.eval_expr(mod_ret_stmt.value, env, state_types)
        builder.state_candidate = saved_cand
        prefix = "" if isinstance(mod_out, _StructTerm | tuple) else "result"
        builder._flatten_outputs(prefix, mod_out, mod_ret_stmt)

    return builder.finalize(four_state=four_state)


def verify_step_graph_contracts(
    graph: GfirStepGraph,
    builder_fn: Callable[
        [ModuleType, Z3StepEncoding],
        Sequence[tuple[str, Sequence[object], object]],
    ],
    *,
    subject: str,
    four_state: bool = False,
    bit_slice_width: int | None = None,
    clause_id: str | None = None,
    timeout_ms: int = 15000,
) -> ContractProofReceipt:
    """Verify user/compiler contract obligations directly on a ``GfirStepGraph``."""

    z3 = _load_z3()
    enc = graph.build_z3_step(four_state=four_state, bit_slice_width=bit_slice_width)
    specs = builder_fn(z3, enc)
    obs: list[ContractObligation] = []
    symbols: dict[str, object] = {}
    if not four_state:
        symbols.update(enc.inputs)
        symbols.update(enc.states)
    for name, assumptions, violation in specs:
        obs.append(
            _check_obligation(
                z3,
                name=name,
                assumptions=[*enc.well_formed, *assumptions],
                violation=violation,
                symbols=symbols,
                clause_id=clause_id,
                timeout_ms=timeout_ms,
            )
        )
    return ContractProofReceipt(
        contract_kind="gfir_step_graph_contract",
        subject=subject,
        parameters={
            "subgraph_digest": graph.subgraph_digest,
            "four_state": int(four_state),
            "num_nodes": len(graph.nodes),
            "num_tables": len(graph.tables),
        },
        obligations=tuple(obs),
    )
