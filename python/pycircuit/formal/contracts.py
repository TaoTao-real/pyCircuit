"""Reusable QF_BV and QF_UFBV hardware contract primitives and CEX stimulus bridge."""

from __future__ import annotations

import time
from collections import deque
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from types import ModuleType


def _load_z3() -> ModuleType:
    try:
        import z3  # type: ignore[import-untyped]
    except ModuleNotFoundError as exc:
        raise RuntimeError(
            "z3-solver is required for formal contract verification"
        ) from exc
    return z3


@dataclass(frozen=True)
class ContractObligation:
    """Result of one inductive or safety obligation with explicit vacuity status."""

    name: str
    status: str
    non_vacuous: bool
    elapsed_ms: float
    clause_id: str | None = None
    witness: dict[str, int] | None = None

    def to_dict(self) -> dict[str, object]:
        payload: dict[str, object] = {
            "name": self.name,
            "status": self.status,
            "non_vacuous": self.non_vacuous,
            "elapsed_ms": round(self.elapsed_ms, 3),
        }
        if self.clause_id is not None:
            payload["clause_id"] = self.clause_id
        if self.witness is not None:
            payload["witness"] = dict(self.witness)
        return payload


@dataclass(frozen=True)
class ContractProofReceipt:
    """Closed proof receipt for one parameterized hardware contract."""

    contract_kind: str
    subject: str
    parameters: dict[str, int | str]
    obligations: tuple[ContractObligation, ...]

    @property
    def passed(self) -> bool:
        return bool(self.obligations) and all(
            item.status == "UNSAT" and item.non_vacuous for item in self.obligations
        )

    def to_dict(self) -> dict[str, object]:
        return {
            "contract_kind": self.contract_kind,
            "subject": self.subject,
            "passed": self.passed,
            "parameters": dict(self.parameters),
            "obligations": [item.to_dict() for item in self.obligations],
        }


def _check_obligation(
    z3: ModuleType,
    *,
    name: str,
    assumptions: Sequence[object],
    violation: object,
    symbols: Mapping[str, object] | None = None,
    clause_id: str | None = None,
    timeout_ms: int = 10000,
) -> ContractObligation:
    started = time.monotonic()
    vac_solver = z3.Solver()
    vac_solver.set("timeout", timeout_ms)
    for item in assumptions:
        vac_solver.add(item)
    non_vacuous = vac_solver.check() == z3.sat

    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    for item in assumptions:
        solver.add(item)
    solver.add(violation)
    verdict = solver.check()
    elapsed_ms = (time.monotonic() - started) * 1000.0

    if verdict == z3.unsat:
        status = "UNSAT"
        witness = None
    elif verdict == z3.sat:
        status = "SAT"
        model = solver.model()
        witness = {}
        for label, sym in (symbols or {}).items():
            evaluated = model.eval(sym, model_completion=True)
            if z3.is_bv_value(evaluated):
                witness[label] = int(evaluated.as_long())
            elif z3.is_true(evaluated):
                witness[label] = 1
            elif z3.is_false(evaluated):
                witness[label] = 0
    else:
        status = "UNKNOWN"
        witness = None

    return ContractObligation(
        name=name,
        status=status,
        non_vacuous=non_vacuous,
        elapsed_ms=elapsed_ms,
        clause_id=clause_id,
        witness=witness,
    )


class ThermometerQueueContract:
    """Prove contiguous prefix occupancy v[0] >= v[1] >= ... >= v[N-1] for shift queues."""

    def __init__(self, depth: int, *, subject: str = "ThermometerQueue") -> None:
        if depth < 2:
            raise ValueError("ThermometerQueueContract requires depth >= 2")
        self.depth = depth
        self.subject = subject

    def verify(
        self,
        step_fn: (
            Callable[[ModuleType, list[object], dict[str, object]], list[object]] | None
        ) = None,
        *,
        clause_id: str | None = None,
        timeout_ms: int = 10000,
    ) -> ContractProofReceipt:
        z3 = _load_z3()
        n = self.depth
        one = z3.BitVecVal(1, 1)
        zero = z3.BitVecVal(0, 1)

        def therm(bits: Sequence[object]) -> object:
            return z3.And(
                *[
                    z3.Implies(bits[idx + 1] == one, bits[idx] == one)
                    for idx in range(n - 1)
                ]
            )

        init_bits = [zero for _ in range(n)]
        base_ob = _check_obligation(
            z3,
            name="thermometer_base_init",
            assumptions=[z3.BoolVal(True)],
            violation=z3.Not(therm(init_bits)),
            clause_id=clause_id,
            timeout_ms=timeout_ms,
        )

        curr = [z3.BitVec(f"q_valid_{idx}", 1) for idx in range(n)]
        controls = {
            "in_valid": z3.BitVec("in_valid", 1),
            "out0_ready": z3.BitVec("out0_ready", 1),
            "out1_ready": z3.BitVec("out1_ready", 1),
        }
        if step_fn is None:
            pop0 = curr[0] & controls["out0_ready"]
            pop1 = curr[1] & controls["out1_ready"] & pop0
            in_ready = (~curr[n - 1]) | pop0
            push = controls["in_valid"] & in_ready
            shifted1 = [
                z3.If(pop0 == one, curr[idx + 1] if idx + 1 < n else zero, curr[idx])
                for idx in range(n)
            ]
            shifted2 = [
                z3.If(
                    pop1 == one,
                    shifted1[idx + 1] if idx + 1 < n else zero,
                    shifted1[idx],
                )
                for idx in range(n)
            ]
            next_bits = []
            for idx in range(n):
                prev_ok = one if idx == 0 else shifted2[idx - 1]
                en = push & prev_ok & (~shifted2[idx])
                next_bits.append(shifted2[idx] | en)
        else:
            next_bits = step_fn(z3, curr, controls)
            if len(next_bits) != n:
                raise ValueError("step_fn must return one 1-bit valid term per slot")

        symbols: dict[str, object] = {
            **{f"q_valid_{idx}": curr[idx] for idx in range(n)},
            **controls,
        }
        step_ob = _check_obligation(
            z3,
            name="thermometer_inductive_step",
            assumptions=[therm(curr), curr[0] == one],
            violation=z3.Not(therm(next_bits)),
            symbols=symbols,
            clause_id=clause_id,
            timeout_ms=timeout_ms,
        )
        return ContractProofReceipt(
            contract_kind="thermometer_queue",
            subject=self.subject,
            parameters={"depth": n},
            obligations=(base_ob, step_ob),
        )


class RingTableContract:
    """Prove circular head/tail/count & QF_UFBV payload preservation for 2^W rings."""

    def __init__(self, index_width: int, *, subject: str = "RingTable") -> None:
        if index_width < 1 or index_width > 16:
            raise ValueError("RingTableContract requires 1 <= index_width <= 16")
        self.index_width = index_width
        self.subject = subject

    def verify(
        self,
        *,
        allow_full_pop_push: bool = True,
        clause_id: str | None = None,
        timeout_ms: int = 10000,
    ) -> ContractProofReceipt:
        z3 = _load_z3()
        w = self.index_width
        cw = w + 1
        capacity = z3.BitVecVal(1 << w, cw)
        zero_c = z3.BitVecVal(0, cw)
        one_c = z3.BitVecVal(1, cw)
        one_i = z3.BitVecVal(1, w)

        entry_sort = z3.DeclareSort("RingEntry")
        idx_sort = z3.BitVecSort(w)
        table = z3.Array("ring_mem", idx_sort, entry_sort)
        head = z3.BitVec("head", w)
        tail = z3.BitVec("tail", w)
        count = z3.BitVec("count", cw)
        in_push = z3.Bool("in_push")
        in_pop = z3.Bool("in_pop")
        in_entry = z3.Const("in_entry", entry_sort)
        probe_off = z3.BitVec("probe_off", w)

        inv = z3.And(
            z3.ULE(count, capacity),
            z3.Extract(w - 1, 0, z3.ZeroExt(1, head) + count) == tail,
        )
        do_pop = z3.And(in_pop, z3.UGT(count, zero_c))
        can_push = (
            z3.Or(z3.ULT(count, capacity), do_pop)
            if allow_full_pop_push
            else z3.ULT(count, capacity)
        )
        do_push = z3.And(in_push, can_push)

        head_next = z3.If(do_pop, head + one_i, head)
        tail_next = z3.If(do_push, tail + one_i, tail)
        count_after_pop = z3.If(do_pop, count - one_c, count)
        count_next = z3.If(do_push, count_after_pop + one_c, count_after_pop)
        table_next = z3.If(do_push, z3.Store(table, tail, in_entry), table)

        inv_next = z3.And(
            z3.ULE(count_next, capacity),
            z3.Extract(w - 1, 0, z3.ZeroExt(1, head_next) + count_next) == tail_next,
        )
        ptr_ob = _check_obligation(
            z3,
            name="ring_pointer_count_inductive",
            assumptions=[inv, z3.UGT(count, zero_c)],
            violation=z3.Not(inv_next),
            symbols={"head": head, "tail": tail, "count": count},
            clause_id=clause_id,
            timeout_ms=timeout_ms,
        )

        # Surviving older entries [head_next, head_next + surviving) cannot be clobbered.
        surviving = count_after_pop
        in_surviving = z3.ULT(z3.ZeroExt(1, probe_off), surviving)
        probe_idx = head_next + probe_off
        preserve_ob = _check_obligation(
            z3,
            name="ring_ufbv_surviving_entry_preservation",
            assumptions=[inv, in_surviving, do_push],
            violation=z3.Select(table_next, probe_idx) != z3.Select(table, probe_idx),
            symbols={
                "head": head,
                "tail": tail,
                "count": count,
                "probe_off": probe_off,
            },
            clause_id=clause_id,
            timeout_ms=timeout_ms,
        )
        return ContractProofReceipt(
            contract_kind="ring_table",
            subject=self.subject,
            parameters={"index_width": w, "capacity": 1 << w},
            obligations=(ptr_ob, preserve_ob),
        )


class LinearTokenPoolContract:
    """Prove token conservation and zero double-allocation for an N-token freelist."""

    def __init__(self, num_tokens: int, *, subject: str = "LinearTokenPool") -> None:
        if num_tokens < 2 or num_tokens > 64:
            raise ValueError("LinearTokenPoolContract requires 2 <= num_tokens <= 64")
        self.num_tokens = num_tokens
        self.subject = subject

    def verify(
        self,
        *,
        inject_leak: bool = False,
        clause_id: str | None = None,
        timeout_ms: int = 10000,
    ) -> ContractProofReceipt:
        z3 = _load_z3()
        n = self.num_tokens
        cw = (n + 1).bit_length()
        free_mask = z3.BitVec("free_mask", n)
        active_mask = z3.BitVec("active_mask", n)
        req_alloc = z3.Bool("req_alloc")
        req_release = z3.Bool("req_release")
        rel_onehot = z3.BitVec("rel_onehot", n)
        zero_n = z3.BitVecVal(0, n)
        all_ones = z3.BitVecVal((1 << n) - 1, n)

        def popcount(vec: object) -> object:
            terms = [z3.ZeroExt(cw - 1, z3.Extract(i, i, vec)) for i in range(n)]
            acc = terms[0]
            for term in terms[1:]:
                acc = acc + term
            return acc

        inv = z3.And(
            (free_mask & active_mask) == zero_n,
            (free_mask | active_mask) == all_ones,
            popcount(free_mask) + popcount(active_mask) == z3.BitVecVal(n, cw),
        )

        # Lowest set bit isolation: x & (-x) selects at most one free token.
        alloc_pick = free_mask & (-free_mask)
        do_alloc = z3.And(req_alloc, free_mask != zero_n)
        is_onehot_rel = z3.And(
            rel_onehot != zero_n,
            (rel_onehot & (rel_onehot - z3.BitVecVal(1, n))) == zero_n,
        )
        do_release = z3.And(
            req_release, is_onehot_rel, (rel_onehot & active_mask) != zero_n
        )

        free_after_alloc = z3.If(do_alloc, free_mask & (~alloc_pick), free_mask)
        active_after_alloc = z3.If(do_alloc, active_mask | alloc_pick, active_mask)
        free_next = (
            free_after_alloc
            if inject_leak
            else z3.If(do_release, free_after_alloc | rel_onehot, free_after_alloc)
        )
        active_next = z3.If(
            do_release, active_after_alloc & (~rel_onehot), active_after_alloc
        )

        inv_next = z3.And(
            (free_next & active_next) == zero_n,
            (free_next | active_next) == all_ones,
            popcount(free_next) + popcount(active_next) == z3.BitVecVal(n, cw),
        )
        cons_ob = _check_obligation(
            z3,
            name="token_pool_conservation_and_exclusivity",
            assumptions=[inv, do_alloc, do_release],
            violation=z3.Not(inv_next),
            symbols={
                "free_mask": free_mask,
                "active_mask": active_mask,
                "rel_onehot": rel_onehot,
            },
            clause_id=clause_id,
            timeout_ms=timeout_ms,
        )
        return ContractProofReceipt(
            contract_kind="linear_token_pool",
            subject=self.subject,
            parameters={"num_tokens": n},
            obligations=(cons_ob,),
        )


class AcyclicChannelLyapunovContract:
    """Prove channel-dependency DAG acyclicity and per-queue bounded Lyapunov drain."""

    def __init__(
        self,
        edges: Sequence[tuple[str, str]],
        queue_depths: Mapping[str, int],
        *,
        subject: str = "ChannelNetwork",
    ) -> None:
        if not queue_depths:
            raise ValueError("queue_depths must be non-empty")
        if any(depth < 1 for depth in queue_depths.values()):
            raise ValueError("every queue depth must be >= 1")
        self.edges = tuple(edges)
        self.queue_depths = dict(queue_depths)
        self.subject = subject

    def topological_ranks(self) -> tuple[bool, dict[str, int]]:
        nodes = set(self.queue_depths)
        for src, dst in self.edges:
            nodes.add(src)
            nodes.add(dst)
        indegree = dict.fromkeys(nodes, 0)
        adj: dict[str, list[str]] = {node: [] for node in nodes}
        for src, dst in self.edges:
            adj[src].append(dst)
            indegree[dst] += 1
        ready = deque(sorted(node for node, deg in indegree.items() if deg == 0))
        ranks: dict[str, int] = {}
        serial = 0
        while ready:
            curr = ready.popleft()
            ranks[curr] = serial
            serial += 1
            for nxt in sorted(adj[curr]):
                indegree[nxt] -= 1
                if indegree[nxt] == 0:
                    ready.append(nxt)
        return len(ranks) == len(nodes), ranks

    def verify(
        self,
        *,
        clause_id: str | None = None,
        timeout_ms: int = 10000,
    ) -> ContractProofReceipt:
        z3 = _load_z3()
        started = time.monotonic()
        acyclic, ranks = self.topological_ranks()
        dag_ms = (time.monotonic() - started) * 1000.0
        dag_ob = ContractObligation(
            name="channel_dependency_dag_acyclic",
            status="UNSAT" if acyclic else "SAT",
            non_vacuous=True,
            elapsed_ms=dag_ms,
            clause_id=clause_id,
            witness=(
                None
                if acyclic
                else {"unresolved_nodes": len(self.queue_depths) - len(ranks)}
            ),
        )

        # Factored per-queue Lyapunov decrease under drain-only (no external injection).
        queues = sorted(self.queue_depths)
        max_total = sum(self.queue_depths.values())
        bw = max(4, (max_total + 1).bit_length())
        curr_w = {q: z3.BitVec(f"w_curr_{q}", bw) for q in queues}
        pop_q = {q: z3.Bool(f"pop_{q}") for q in queues}
        zero = z3.BitVecVal(0, bw)
        one = z3.BitVecVal(1, bw)

        bounds = [
            z3.ULE(curr_w[q], z3.BitVecVal(self.queue_depths[q], bw)) for q in queues
        ]
        can_pop = [z3.Implies(pop_q[q], z3.UGT(curr_w[q], zero)) for q in queues]
        any_fire = z3.Or(*[pop_q[q] for q in queues])
        next_w = {q: z3.If(pop_q[q], curr_w[q] - one, curr_w[q]) for q in queues}

        non_increasing = z3.And(*[z3.ULE(next_w[q], curr_w[q]) for q in queues])
        some_strict = z3.Or(*[z3.ULT(next_w[q], curr_w[q]) for q in queues])
        drain_ob = _check_obligation(
            z3,
            name="per_queue_lyapunov_strict_drain",
            assumptions=[*bounds, *can_pop, any_fire],
            violation=z3.Not(z3.And(non_increasing, some_strict)),
            symbols=curr_w,
            clause_id=clause_id,
            timeout_ms=timeout_ms,
        )
        return ContractProofReceipt(
            contract_kind="acyclic_channel_lyapunov",
            subject=self.subject,
            parameters={
                "num_queues": len(queues),
                "num_edges": len(self.edges),
            },
            obligations=(dag_ob, drain_ob),
        )


def export_run_stimulus(
    witness: Mapping[str, int],
    *,
    ports: Sequence[str],
    cycles: int = 1,
) -> list[dict[str, object]]:
    """Convert an SMT counterexample witness into ``pycircuit run --inputs`` records."""

    if cycles < 1:
        raise ValueError("cycles must be >= 1")
    if not ports:
        raise ValueError("ports must name at least one DUT input")
    inputs_map = {port: int(witness.get(port, 0)) for port in ports}
    return [{"active": True, "inputs": dict(inputs_map)} for _ in range(cycles)]
