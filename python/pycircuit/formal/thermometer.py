"""Exact gfsim::FourState Kleene thermometer proof for IssueQueue2Picker lowering."""

from __future__ import annotations

import time
from dataclasses import dataclass
from types import ModuleType

from .contracts import (
    ContractObligation,
    ContractProofReceipt,
    _check_obligation,
    _load_z3,
)


@dataclass(frozen=True)
class FourStateVec:
    """Symbolic W-bit value/known/z planes matching ``include/gfsim/four_state.h``."""

    width: int
    value: object
    known: object
    z: object


def _fs_const(z3: ModuleType, val: int, width: int) -> FourStateVec:
    return FourStateVec(
        width=width,
        value=z3.BitVecVal(val, width),
        known=z3.BitVecVal((1 << width) - 1, width),
        z=z3.BitVecVal(0, width),
    )


def _fs_sym(z3: ModuleType, prefix: str, width: int) -> tuple[FourStateVec, object]:
    val = z3.BitVec(f"{prefix}_v", width)
    knw = z3.BitVec(f"{prefix}_k", width)
    z_m = z3.BitVec(f"{prefix}_z", width)
    inv = (knw & z_m) == z3.BitVecVal(0, width)
    return FourStateVec(width=width, value=val, known=knw, z=z_m), inv


def _fs_not(z3: ModuleType, x: FourStateVec) -> FourStateVec:
    return FourStateVec(
        width=x.width,
        value=~x.value,
        known=x.known,
        z=z3.BitVecVal(0, x.width),
    )


def _fs_and(z3: ModuleType, lhs: FourStateVec, rhs: FourStateVec) -> FourStateVec:
    zero = (lhs.known & (~lhs.value)) | (rhs.known & (~rhs.value))
    one = lhs.known & lhs.value & rhs.known & rhs.value
    return FourStateVec(
        width=lhs.width,
        value=lhs.value & rhs.value,
        known=zero | one,
        z=z3.BitVecVal(0, lhs.width),
    )


def _fs_or(z3: ModuleType, lhs: FourStateVec, rhs: FourStateVec) -> FourStateVec:
    one = (lhs.known & lhs.value) | (rhs.known & rhs.value)
    zero = lhs.known & (~lhs.value) & rhs.known & (~rhs.value)
    return FourStateVec(
        width=lhs.width,
        value=lhs.value | rhs.value,
        known=zero | one,
        z=z3.BitVecVal(0, lhs.width),
    )


def _fs_select(
    z3: ModuleType,
    cond: FourStateVec,
    when_true: FourStateVec,
    when_false: FourStateVec,
) -> FourStateVec:
    one1 = z3.BitVecVal(1, 1)
    cond_known = cond.known == one1
    cond_true = cond.value == one1
    common_known = (
        when_true.known & when_false.known & (~(when_true.value ^ when_false.value))
    )
    common_z = when_true.z & when_false.z
    merged = FourStateVec(
        width=when_true.width,
        value=when_true.value,
        known=common_known,
        z=common_z,
    )
    chosen_known = FourStateVec(
        width=when_true.width,
        value=z3.If(cond_true, when_true.value, when_false.value),
        known=z3.If(cond_true, when_true.known, when_false.known),
        z=z3.If(cond_true, when_true.z, when_false.z),
    )
    return FourStateVec(
        width=when_true.width,
        value=z3.If(cond_known, chosen_known.value, merged.value),
        known=z3.If(cond_known, chosen_known.known, merged.known),
        z=z3.If(cond_known, chosen_known.z, merged.z),
    )


def _fs_case_eq(z3: ModuleType, lhs: FourStateVec, rhs: FourStateVec) -> object:
    zero = z3.BitVecVal(0, lhs.width)
    return z3.And(
        lhs.known == rhs.known,
        lhs.z == rhs.z,
        ((lhs.value ^ rhs.value) & lhs.known) == zero,
    )


def _kleene_rank_1bit(z3: ModuleType, bit: FourStateVec) -> object:
    """Truth rank in {0, X, 1}: 0 -> 0, X -> 1, 1 -> 2."""
    one = z3.BitVecVal(1, 1)
    return z3.If(
        bit.known == one,
        z3.If(bit.value == one, z3.BitVecVal(2, 2), z3.BitVecVal(0, 2)),
        z3.BitVecVal(1, 2),
    )


def _step_issue_queue_4state(
    z3: ModuleType,
    valid_q: list[FourStateVec],
    data_q: list[FourStateVec],
    in_valid: FourStateVec,
    in_data: FourStateVec,
    out0_ready: FourStateVec,
    out1_ready: FourStateVec,
    *,
    use_thermometer_edge: bool,
) -> tuple[dict[str, FourStateVec], list[FourStateVec], list[FourStateVec]]:
    n = len(valid_q)
    zero1 = _fs_const(z3, 0, 1)
    pop0 = _fs_and(z3, valid_q[0], out0_ready)
    pop1 = _fs_and(z3, _fs_and(z3, valid_q[1], out1_ready), pop0)
    in_ready = _fs_or(z3, _fs_not(z3, valid_q[n - 1]), pop0)
    push = _fs_and(z3, in_valid, in_ready)

    outputs = {
        "in_ready": in_ready,
        "out0_valid": valid_q[0],
        "out0_data": data_q[0],
        "out1_valid": valid_q[1],
        "out1_data": data_q[1],
    }

    a1_v: list[FourStateVec] = []
    a1_d: list[FourStateVec] = []
    for idx in range(n):
        if idx + 1 < n:
            a1_v.append(_fs_select(z3, pop0, valid_q[idx + 1], valid_q[idx]))
            a1_d.append(_fs_select(z3, pop0, data_q[idx + 1], data_q[idx]))
        else:
            a1_v.append(_fs_select(z3, pop0, zero1, valid_q[idx]))
            a1_d.append(_fs_select(z3, pop0, data_q[idx], data_q[idx]))

    a2_v: list[FourStateVec] = []
    a2_d: list[FourStateVec] = []
    for idx in range(n):
        if idx + 1 < n:
            a2_v.append(_fs_select(z3, pop1, a1_v[idx + 1], a1_v[idx]))
            a2_d.append(_fs_select(z3, pop1, a1_d[idx + 1], a1_d[idx]))
        else:
            a2_v.append(_fs_select(z3, pop1, zero1, a1_v[idx]))
            a2_d.append(_fs_select(z3, pop1, a1_d[idx], a1_d[idx]))

    en: list[FourStateVec] = []
    if use_thermometer_edge:
        en.append(_fs_and(z3, push, _fs_not(z3, a2_v[0])))
        for idx in range(1, n):
            en.append(
                _fs_and(z3, _fs_and(z3, push, a2_v[idx - 1]), _fs_not(z3, a2_v[idx]))
            )
    else:
        pref = push
        for idx in range(n):
            en.append(_fs_and(z3, pref, _fs_not(z3, a2_v[idx])))
            if idx + 1 < n:
                pref = _fs_and(z3, pref, a2_v[idx])

    next_v = [_fs_or(z3, a2_v[idx], en[idx]) for idx in range(n)]
    next_d = [_fs_select(z3, en[idx], in_data, a2_d[idx]) for idx in range(n)]
    return outputs, next_v, next_d


def verify_issue_queue_thermometer(
    depth: int = 4,
    data_width: int = 8,
    *,
    clause_id: str | None = None,
    timeout_ms: int = 15000,
) -> tuple[ContractProofReceipt, dict[str, int]]:
    """Prove 4-state Kleene thermometer invariance and O(N)->O(1) step equivalence.

    Also confirms that an unconditional 1-step combinational LEC fails on an
    unreachable holey state, returning that witness alongside the passed receipt.
    """

    if depth < 2:
        raise ValueError("IssueQueue2Picker thermometer proof requires depth >= 2")
    if data_width < 1:
        raise ValueError("data_width must be >= 1")
    z3 = _load_z3()

    valid_q: list[FourStateVec] = []
    data_q: list[FourStateVec] = []
    well_formed: list[object] = []
    for idx in range(depth):
        v_sym, v_ok = _fs_sym(z3, f"s{idx}_valid", 1)
        d_sym, d_ok = _fs_sym(z3, f"s{idx}_data", data_width)
        valid_q.append(v_sym)
        data_q.append(d_sym)
        # Committed valid bits start known-0 and update via bit_or (zMask == 0).
        well_formed.extend([v_ok, v_sym.z == z3.BitVecVal(0, 1), d_ok])

    in_valid, iv_ok = _fs_sym(z3, "in_valid", 1)
    in_data, id_ok = _fs_sym(z3, "in_data", data_width)
    out0_ready, r0_ok = _fs_sym(z3, "out0_ready", 1)
    out1_ready, r1_ok = _fs_sym(z3, "out1_ready", 1)
    well_formed.extend([iv_ok, id_ok, r0_ok, r1_ok])

    def kleene_therm(v_list: list[FourStateVec]) -> object:
        ranks = [_kleene_rank_1bit(z3, item) for item in v_list]
        return z3.And(
            *[z3.UGE(ranks[idx], ranks[idx + 1]) for idx in range(depth - 1)],
            *[item.z == z3.BitVecVal(0, 1) for item in v_list],
        )

    out_orig, nv_orig, nd_orig = _step_issue_queue_4state(
        z3,
        valid_q,
        data_q,
        in_valid,
        in_data,
        out0_ready,
        out1_ready,
        use_thermometer_edge=False,
    )
    out_opt, nv_opt, nd_opt = _step_issue_queue_4state(
        z3,
        valid_q,
        data_q,
        in_valid,
        in_data,
        out0_ready,
        out1_ready,
        use_thermometer_edge=True,
    )

    step_equiv = z3.And(
        *[_fs_case_eq(z3, out_orig[k], out_opt[k]) for k in sorted(out_orig)],
        *[_fs_case_eq(z3, nv_orig[i], nv_opt[i]) for i in range(depth)],
        *[_fs_case_eq(z3, nd_orig[i], nd_opt[i]) for i in range(depth)],
    )

    # 1. Confirm unconditional combinational equivalence fails on holey state.
    started = time.monotonic()
    comb_solver = z3.Solver()
    comb_solver.set("timeout", timeout_ms)
    for item in well_formed:
        comb_solver.add(item)
    for idx in range(depth):
        comb_solver.add(valid_q[idx].known == z3.BitVecVal(1, 1))
    comb_solver.add(in_valid.known == z3.BitVecVal(1, 1))
    comb_solver.add(out0_ready.known == z3.BitVecVal(1, 1))
    comb_solver.add(out1_ready.known == z3.BitVecVal(1, 1))
    comb_solver.add(z3.Not(step_equiv))
    if comb_solver.check() != z3.sat:
        raise RuntimeError(
            "expected combinational divergence on unreachable holey state"
        )
    comb_model = comb_solver.model()
    holey_witness = {
        f"s{idx}_valid": int(
            comb_model.eval(valid_q[idx].value, model_completion=True).as_long()
        )
        for idx in range(depth)
    }
    _ = (time.monotonic() - started) * 1000.0

    # 2. Prove base init satisfies Kleene thermometer invariant.
    init_valid = [_fs_const(z3, 0, 1) for _ in range(depth)]
    base_ob: ContractObligation = _check_obligation(
        z3,
        name="four_state_kleene_thermometer_init",
        assumptions=[z3.BoolVal(True)],
        violation=z3.Not(kleene_therm(init_valid)),
        clause_id=clause_id,
        timeout_ms=timeout_ms,
    )

    # 3. Prove Kleene thermometer invariant is inductive under arbitrary 0/1/X/Z inputs.
    ind_ob = _check_obligation(
        z3,
        name="four_state_kleene_thermometer_inductive",
        assumptions=[
            *well_formed,
            kleene_therm(valid_q),
            in_valid.known == z3.BitVecVal(0, 1),
        ],
        violation=z3.Not(kleene_therm(nv_opt)),
        clause_id=clause_id,
        timeout_ms=timeout_ms,
    )
    # Full inductive step without restricting in_valid knownness (non-vacuous via X/0/1).
    full_ind_ob = _check_obligation(
        z3,
        name="four_state_kleene_thermometer_inductive_all_inputs",
        assumptions=[*well_formed, kleene_therm(valid_q)],
        violation=z3.Not(kleene_therm(nv_opt)),
        clause_id=clause_id,
        timeout_ms=timeout_ms,
    )

    # 4. Prove exact Bits4 (value, known, z) parityEquivalence under Kleene thermometer invariant.
    equiv_ob = _check_obligation(
        z3,
        name="four_state_case_eq_step_equivalence",
        assumptions=[*well_formed, kleene_therm(valid_q)],
        violation=z3.Not(step_equiv),
        clause_id=clause_id,
        timeout_ms=timeout_ms,
    )

    receipt = ContractProofReceipt(
        contract_kind="four_state_thermometer_lowering",
        subject=f"IssueQueue2Picker_N{depth}_W{data_width}",
        parameters={"depth": depth, "data_width": data_width},
        obligations=(base_ob, ind_ob, full_ind_ob, equiv_ob),
    )
    return receipt, holey_witness
