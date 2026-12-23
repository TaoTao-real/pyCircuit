"""End-to-end M1 zero-mirror verification directly from live @ac.module sources."""

from __future__ import annotations

import time
from pathlib import Path

import pytest
from pycircuit.formal import (
    extract_module_step_graph,
    load_gfir_step_graph,
    verify_step_graph_contracts,
)
from pycircuit.formal.thermometer import _kleene_rank_1bit

pytestmark = pytest.mark.unit
ROOT = Path(__file__).resolve().parents[2]
ISSUE_QUEUE_PY = ROOT / "examples/issue_queue_2picker/issue_queue_2picker.py"
WSE_MODEL_DIR = ROOT / "designs/wse/wse-lite/model"
WSE_ROUTER_PY = WSE_MODEL_DIR / "router.py"

RING_TABLE_MODULE_SRC = """\
import pycircuit as ac

CAP = 32
IDX_W = 5
CNT_W = 6


@ac.module
def NativeTableRing(
    in_push: ac.u1,
    in_pop: ac.u1,
    in_data: ac.u32,
    probe_off: ac.bits[IDX_W],
) -> tuple[ac.u32, ac.bits[CNT_W]]:
    mem: ac.table[CAP, ac.u32] = 0
    head: ac.bits[IDX_W] = 0
    tail: ac.bits[IDX_W] = 0
    count: ac.bits[CNT_W] = 0

    @ac.rule
    def step() -> tuple[ac.u32, ac.bits[CNT_W]]:
        h_q = head
        t_q = tail
        c_q = count
        do_pop = (in_pop == 1) & (c_q > 0)
        can_push = (c_q < CAP) | do_pop
        do_push = (in_push == 1) & can_push
        h_next = (h_q + 1) if do_pop else h_q
        t_next = (t_q + 1) if do_push else t_q
        c_mid = (c_q - 1) if do_pop else c_q
        c_next = (c_mid + 1) if do_push else c_mid
        if do_push:
            mem[t_q] = in_data
        head = h_next
        tail = t_next
        count = c_next
        return (mem[h_next + probe_off], c_next)

    return step
"""


def test_zero_mirror_issue_queue_four_state_and_tamper_localization(
    tmp_path: Path,
) -> None:
    pytest.importorskip("z3")
    graph = extract_module_step_graph(
        ISSUE_QUEUE_PY,
        module_name="IssueQueue2Picker",
        source_root=ISSUE_QUEUE_PY.parent,
    )
    assert graph.payload_only_inputs == ("in_data",)
    assert graph.bit_slice_symmetric_inputs == ("in_data",)
    assert graph.state_groups["s*_valid"] == (
        "s0_valid",
        "s1_valid",
        "s2_valid",
        "s3_valid",
    )
    # Round-trip through JSON loader matches C++ pycircuit-gfir-smt --graph contract.
    reloaded = load_gfir_step_graph(graph.to_dict())
    assert reloaded.subgraph_digest == graph.subgraph_digest

    def obligations(z3_mod, enc):
        zero1 = z3_mod.BitVecVal(0, 1)
        curr_v = [enc.states[f"s{i}_valid"] for i in range(4)]
        next_v = [enc.next_states[f"s{i}_valid"] for i in range(4)]
        curr_ranks = [_kleene_rank_1bit(z3_mod, v) for v in curr_v]
        next_ranks = [_kleene_rank_1bit(z3_mod, v) for v in next_v]
        inv_curr = z3_mod.And(
            *[z3_mod.UGE(curr_ranks[i], curr_ranks[i + 1]) for i in range(3)],
            *[v.z == zero1 for v in curr_v],
        )
        inv_next = z3_mod.And(
            *[z3_mod.UGE(next_ranks[i], next_ranks[i + 1]) for i in range(3)],
            *[v.z == zero1 for v in next_v],
        )
        return [
            (
                "captured_four_state_thermometer_inductive",
                [inv_curr],
                z3_mod.Not(inv_next),
            )
        ]

    receipt = verify_step_graph_contracts(
        reloaded,
        obligations,
        subject="CapturedIssueQueue2Picker",
        four_state=True,
        bit_slice_width=2,
        clause_id="IQ-M1-001",
    )
    assert receipt.passed

    # Tamper 1 line in a copy of issue_queue_2picker.py: verify Merkle hash changes
    # and causal source localization pinpoints the exact mutated line.
    tampered_py = tmp_path / "issue_queue_2picker.py"
    src_text = ISSUE_QUEUE_PY.read_text(encoding="utf-8")
    bad_text = src_text.replace(
        "en3 = push & a2_2.valid & ~a2_3.valid",
        "en3 = push & ~a2_3.valid",
    )
    tampered_py.write_text(bad_text, encoding="utf-8")
    bad_graph = extract_module_step_graph(
        tampered_py, module_name="IssueQueue2Picker", source_root=tmp_path
    )
    assert bad_graph.subgraph_digest != graph.subgraph_digest
    bad_receipt = verify_step_graph_contracts(
        bad_graph,
        obligations,
        subject="TamperedIssueQueue2Picker",
        four_state=True,
        bit_slice_width=2,
    )
    assert not bad_receipt.passed
    causal_lines = bad_graph.localize_cone_sources(["s3_valid"])
    mutated_lineno = next(
        idx
        for idx, ln in enumerate(bad_text.splitlines(), 1)
        if "en3 = push & ~a2_3.valid" in ln
    )
    assert any(int(row["line"]) == mutated_lineno for row in causal_lines)


def test_zero_mirror_wse_lite_router_captured_proof() -> None:
    pytest.importorskip("z3")
    graph = extract_module_step_graph(
        WSE_ROUTER_PY,
        module_name="Router",
        source_root=WSE_MODEL_DIR,
    )
    # Non-control Flit payload fields are automatically detected as payload-only.
    assert "local_flit_dst_addr" in graph.payload_only_inputs
    assert "north_flit_effective_bytes" in graph.payload_only_inputs
    assert "local_flit_route" not in graph.payload_only_inputs

    def router_obligations(z3_mod, enc):
        one1 = z3_mod.BitVecVal(1, 1)
        fault = enc.outputs["out2"]
        pops = [enc.outputs[f"out{idx}"] for idx in (3, 8, 9, 10, 11)]
        pushes = [enc.outputs[f"out{idx}"] for idx in (4, 5, 6, 7)]
        spaces = [
            enc.inputs["space_north"],
            enc.inputs["space_east"],
            enc.inputs["space_south"],
            enc.inputs["space_west"],
        ]
        any_arrival = z3_mod.Or(
            enc.inputs["north_valid"] == one1,
            enc.inputs["east_valid"] == one1,
            enc.inputs["south_valid"] == one1,
            enc.inputs["west_valid"] == one1,
        )
        zero1 = z3_mod.BitVecVal(0, 1)
        pop_sum = sum(
            (z3_mod.ZeroExt(3, p) for p in pops),
            z3_mod.BitVecVal(0, 4),
        )
        return [
            (
                "captured_router_no_silent_drop",
                [any_arrival],
                z3_mod.And(
                    fault == zero1,
                    pop_sum != z3_mod.BitVecVal(1, 4),
                ),
            ),
            (
                "captured_router_space_and_no_turnback",
                [pop_sum == z3_mod.BitVecVal(1, 4)],
                z3_mod.Or(
                    *[
                        z3_mod.And(pushes[d] == one1, spaces[d] == zero1)
                        for d in range(4)
                    ],
                    *[
                        z3_mod.And(pushes[d] == one1, pops[d + 1] == one1)
                        for d in range(4)
                    ],
                ),
            ),
        ]

    receipt = verify_step_graph_contracts(
        graph,
        router_obligations,
        subject="CapturedWseLiteRouter",
        four_state=False,
        clause_id="WSE-M1-001",
    )
    assert receipt.passed


def test_native_table_array_capacity_independence(tmp_path: Path) -> None:
    pytest.importorskip("z3")
    src_file = tmp_path / "ring_table.py"
    src_file.write_text(RING_TABLE_MODULE_SRC, encoding="utf-8")

    timings: dict[int, float] = {}
    for cap, idx_w, cnt_w in ((32, 5, 6), (64, 6, 7), (128, 7, 8)):
        graph = extract_module_step_graph(
            src_file,
            module_name="NativeTableRing",
            source_root=tmp_path,
            const_overrides={"CAP": cap, "IDX_W": idx_w, "CNT_W": cnt_w},
        )
        assert graph.tables["mem"]["size"] == cap
        assert graph.payload_only_inputs == ("in_data",)

        def ring_obs(z3_mod, enc, cap_val=cap, w_idx=idx_w, w_cnt=cnt_w):
            cap_bv = z3_mod.BitVecVal(cap_val, w_cnt)
            h_q = enc.states["head"]
            t_q = enc.states["tail"]
            c_q = enc.states["count"]
            h_n = enc.next_states["head"]
            t_n = enc.next_states["tail"]
            c_n = enc.next_states["count"]
            inv_q = z3_mod.And(
                z3_mod.ULE(c_q, cap_bv),
                z3_mod.Extract(w_idx - 1, 0, z3_mod.ZeroExt(1, h_q) + c_q) == t_q,
            )
            inv_n = z3_mod.And(
                z3_mod.ULE(c_n, cap_bv),
                z3_mod.Extract(w_idx - 1, 0, z3_mod.ZeroExt(1, h_n) + c_n) == t_n,
            )
            # Surviving entry preservation via native Z3 Array Select/Store.
            do_pop = z3_mod.And(
                enc.inputs["in_pop"] == z3_mod.BitVecVal(1, 1),
                z3_mod.UGT(c_q, z3_mod.BitVecVal(0, w_cnt)),
            )
            surviving = z3_mod.If(do_pop, c_q - z3_mod.BitVecVal(1, w_cnt), c_q)
            off = enc.inputs["probe_off"]
            in_window = z3_mod.ULT(z3_mod.ZeroExt(1, off), surviving)
            old_val = z3_mod.Select(enc.tables["mem"], h_n + off)
            new_val = enc.outputs["out0"]
            return [
                ("native_table_ring_ptr_inductive", [inv_q], z3_mod.Not(inv_n)),
                (
                    "native_table_surviving_row_preserved",
                    [inv_q, in_window],
                    new_val != old_val,
                ),
            ]

        t0 = time.monotonic()
        receipt = verify_step_graph_contracts(
            graph,
            ring_obs,
            subject=f"NativeTableRing_{cap}",
            clause_id="RING-M1-001",
        )
        timings[cap] = (time.monotonic() - t0) * 1000.0
        assert receipt.passed

    # Native SMT Array encoding keeps 128-slot proof well under 2 seconds (O(1) scaling).
    assert timings[128] < 2000.0


def test_four_state_shift_semantics_match_gfsim_four_state() -> None:
    pytest.importorskip("z3")
    raw_graph = {
        "four_state": True,
        "nodes": {
            "i_val": {"op": "input", "width": 4, "args": []},
            "i_amt_narrow": {"op": "input", "width": 2, "args": []},
            "i_amt_wide": {"op": "input", "width": 8, "args": []},
            "v0": {"op": "shl", "width": 4, "args": ["i_val", "i_amt_narrow"]},
            "v1": {"op": "lshr", "width": 4, "args": ["i_val", "i_amt_wide"]},
            "v2": {"op": "ashr", "width": 4, "args": ["i_val", "i_amt_narrow"]},
        },
        "outputs": {"shl_out": "v0", "lshr_out": "v1", "ashr_out": "v2"},
        "order": ["v0", "v1", "v2"],
    }
    graph = load_gfir_step_graph(raw_graph)

    def shift_obs(z3_mod, enc):
        val = enc.inputs["val"]
        amt2 = enc.inputs["amt_narrow"]
        amt8 = enc.inputs["amt_wide"]
        shl_o = enc.outputs["shl_out"]
        lshr_o = enc.outputs["lshr_out"]
        ashr_o = enc.outputs["ashr_out"]
        # Partial X/Z input: 4'bzx10 -> v=0b0010, k=0b0011, z=0b1000.
        # Shift left by known 2'd1 -> 4'bx100 -> v=0b0100, k=0b0111, z=0b0000.
        assumptions_shl = [
            val.value == z3_mod.BitVecVal(0b0010, 4),
            val.known == z3_mod.BitVecVal(0b0011, 4),
            val.z == z3_mod.BitVecVal(0b1000, 4),
            amt2.value == z3_mod.BitVecVal(1, 2),
            amt2.known == z3_mod.BitVecVal(0b11, 2),
            amt2.z == z3_mod.BitVecVal(0, 2),
        ]
        bad_shl = z3_mod.Or(
            shl_o.value != z3_mod.BitVecVal(0b0100, 4),
            shl_o.known != z3_mod.BitVecVal(0b0111, 4),
            shl_o.z != z3_mod.BitVecVal(0b0000, 4),
            (shl_o.known & shl_o.z) != z3_mod.BitVecVal(0, 4),
        )
        # Wide shift 8'd16 (>= 4) saturates lshr to known 4'b0000 even on X/Z input!
        assumptions_sat = [
            amt8.value == z3_mod.BitVecVal(16, 8),
            amt8.known == z3_mod.BitVecVal(0xFF, 8),
            amt8.z == z3_mod.BitVecVal(0, 8),
        ]
        bad_sat = z3_mod.Or(
            lshr_o.value != z3_mod.BitVecVal(0, 4),
            lshr_o.known != z3_mod.BitVecVal(0b1111, 4),
            lshr_o.z != z3_mod.BitVecVal(0, 4),
        )
        # Invariant (known & z) == 0 holds universally across all four-state shifts.
        bad_inv = z3_mod.Or(
            (shl_o.known & shl_o.z) != z3_mod.BitVecVal(0, 4),
            (lshr_o.known & lshr_o.z) != z3_mod.BitVecVal(0, 4),
            (ashr_o.known & ashr_o.z) != z3_mod.BitVecVal(0, 4),
        )
        return [
            ("four_state_shl_partial_xz_exact", assumptions_shl, bad_shl),
            ("four_state_lshr_wide_saturating", assumptions_sat, bad_sat),
            ("four_state_shift_disjoint_masks", [], bad_inv),
        ]

    receipt = verify_step_graph_contracts(
        graph, shift_obs, subject="FourStateShifts", four_state=True
    )
    assert receipt.passed


def test_nested_if_elif_else_capture_and_fail_closed_rejection(
    tmp_path: Path,
) -> None:
    pytest.importorskip("z3")
    fsm_src = """\
import pycircuit as ac


@ac.module
def PhaseFsm(fault: ac.u1, launch: ac.u1, done: ac.u1) -> tuple[ac.u3, ac.u1]:
    phase: ac.u3 = 0
    tick: ac.u8 = 0
    active = (phase == 1) | (phase == 2)

    @ac.rule
    def advance() -> None:
        if fault != 0:
            phase = 4
        elif phase == 0:
            if launch != 0:
                phase = 1
                tick = 0
        elif phase == 1:
            tick = tick + 1
            phase = 2
        elif phase == 2:
            if done != 0:
                phase = 3
            else:
                tick = tick + 1
        elif phase == 3:
            phase = 0
            tick = 0

    return phase, active
"""
    fsm_py = tmp_path / "phase_fsm.py"
    fsm_py.write_text(fsm_src, encoding="utf-8")
    g2 = extract_module_step_graph(fsm_py, module_name="PhaseFsm", four_state=False)
    g4 = extract_module_step_graph(fsm_py, module_name="PhaseFsm", four_state=True)
    assert g2.subgraph_digest != g4.subgraph_digest

    def fsm_obs(z3_mod, enc):
        p_q = enc.states["phase"]
        p_n = enc.next_states["phase"]
        in_legal = z3_mod.ULE(p_q, z3_mod.BitVecVal(4, 3))
        out_illegal = z3_mod.UGT(p_n, z3_mod.BitVecVal(4, 3))
        return [("phase_fsm_legal_range_inductive", [in_legal], out_illegal)]

    receipt = verify_step_graph_contracts(g2, fsm_obs, subject="PhaseFsm")
    assert receipt.passed

    bad_src = fsm_src.replace(
        "            tick = tick + 1",
        "            for _i in range(2):\n                tick = tick + 1",
        1,
    )
    bad_py = tmp_path / "bad_fsm.py"
    bad_py.write_text(bad_src, encoding="utf-8")
    with pytest.raises(ValueError, match="unsupported statement For"):
        extract_module_step_graph(bad_py, module_name="PhaseFsm")
