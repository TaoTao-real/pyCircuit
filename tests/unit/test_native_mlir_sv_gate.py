"""Unit and integration tests for native C++ MLIR stateful rewrites and the SV gate."""

from __future__ import annotations

from pathlib import Path

import pytest
from pycircuit import _native_verify
from pycircuit._driver import _DriverError, compile_command, link_command
from pycircuit._publication import _PublicationError
from pycircuit.cli import main as cli_main
from pycircuit.formal.__main__ import _render_shift_fifo_source
from pycircuit.formal.sv_gate import (
    SV_GATE_SCHEMA,
    audit_yosys_gate_synthesis,
    compile_and_emit_sv_pair,
    discover_sv_gate_tools,
    prove_sv_fault_injection_rejected,
    prove_yosys_smt2_inductive_refinement,
    run_iverilog_four_state_lockstep,
    verify_builtin_fifo_sv,
)

REPO_ROOT = Path(__file__).resolve().parents[2]


def _has_native_helpers() -> bool:
    try:
        for kind in ("source-unit", "design", "optimizer", "emit"):
            _native_verify.native_helper(kind)
    except _PublicationError:
        return False
    return True


def test_cli_link_rejects_stateful_rewrites_with_verify_only(tmp_path: Path) -> None:
    rc = cli_main(
        [
            "link",
            "--from-gfir",
            str(tmp_path / "dummy_gfir"),
            "--verify-only",
            "--stateful-rewrites",
        ]
    )
    assert rc == 1
    with pytest.raises(_DriverError, match="--verify-only forbids"):
        link_command(
            from_gfir=tmp_path / "dummy_gfir",
            verify_only=True,
            stateful_rewrites=True,
        )


def test_cli_link_rejects_unknown_optimization_goal(tmp_path: Path) -> None:
    with pytest.raises(_DriverError, match="optimization goal"):
        link_command(
            units=[tmp_path / "u"],
            top="m.Top",
            output=tmp_path / "out.ac",
            stateful_rewrites=True,
            optimization_goal="invalid",
        )


def test_native_mlir_cost_cutoffs_contracts_and_negative_gates(
    tmp_path: Path,
) -> None:
    if not _has_native_helpers():
        pytest.skip("native C++/MLIR helpers are not installed in this environment")

    # 1. Cost-model cutoff: ShiftFifo(8, 16) is skipped under fmax (N < 16), rewritten under balanced.
    f8 = tmp_path / "fifo8.py"
    f8.write_text(_render_shift_fifo_source(8, 16), encoding="utf-8")
    pair_fmax = compile_and_emit_sv_pair(
        [f8],
        source_root=tmp_path,
        top="fifo8.ShiftFifo",
        out_dir=tmp_path / "f8_fmax",
        optimization_goal="fmax",
    )
    assert pair_fmax["gfir_changed"] is False
    assert pair_fmax["reset_none_instances"] == 0

    pair_bal = compile_and_emit_sv_pair(
        [f8],
        source_root=tmp_path,
        top="fifo8.ShiftFifo",
        out_dir=tmp_path / "f8_bal",
        optimization_goal="balanced",
    )
    assert pair_bal["gfir_changed"] is True
    assert pair_bal["reset_none_instances"] == 1
    assert pair_bal["uninitialized_instances"] == 1

    # 2. Frontend contract={'rewrite_policy': 'forbid'} prevents native MLIR rewrite;
    #    contract={'rewrite_policy': 'lockstep', ...} permits rewrite and drops cleanly at HWIR.
    f8_forbid = tmp_path / "fifo8_forbid.py"
    f8_forbid.write_text(
        _render_shift_fifo_source(
            8,
            16,
            contract_literal="contract={'rewrite_policy': 'forbid', 'notes': 'keep shift'}",
        ),
        encoding="utf-8",
    )
    pair_forbid = compile_and_emit_sv_pair(
        [f8_forbid],
        source_root=tmp_path,
        top="fifo8_forbid.ShiftFifo",
        out_dir=tmp_path / "f8_forbid_out",
    )
    assert pair_forbid["gfir_changed"] is False
    assert pair_forbid["reset_none_instances"] == 0

    f8_lockstep = tmp_path / "fifo8_lockstep.py"
    f8_lockstep.write_text(
        _render_shift_fifo_source(
            8,
            16,
            contract_literal=(
                "contract={'rewrite_policy': 'lockstep', "
                "'ndf_implements': ['REQ-01'], 'invariants': ['count <= 8']}"
            ),
        ),
        encoding="utf-8",
    )
    pair_lockstep = compile_and_emit_sv_pair(
        [f8_lockstep],
        source_root=tmp_path,
        top="fifo8_lockstep.ShiftFifo",
        out_dir=tmp_path / "f8_lockstep_out",
    )
    assert pair_lockstep["gfir_changed"] is True
    assert pair_lockstep["reset_none_instances"] == 1
    assert "formal_contract" not in Path(pair_lockstep["after_ac"]).read_text(  # type: ignore[arg-type]
        encoding="utf-8"
    )

    # 3. Fail-closed rejection of invalid contract key in native C++ source compiler.
    bad_contract = tmp_path / "bad_contract.py"
    bad_contract.write_text(
        "import pycircuit as ac\n"
        "@ac.module(contract={'unknown_key': 1})\n"
        "def Bad(x: ac.u8) -> ac.u8:\n"
        "    return x\n",
        encoding="utf-8",
    )
    with pytest.raises((_DriverError, _PublicationError), match="contract key"):
        compile_command(
            source=bad_contract,
            source_root=tmp_path,
            output=tmp_path / "bad_u",
        )

    # 4. Buggy unmasked table (`LeakySegmentTable`) and `IssueQueue2Picker` must NOT rewrite!
    leaky = tmp_path / "leaky.py"
    leaky.write_text(
        _render_shift_fifo_source(8, 16, unmasked_table_bug=True),
        encoding="utf-8",
    )
    pair_leaky = compile_and_emit_sv_pair(
        [leaky],
        source_root=tmp_path,
        top="leaky.LeakySegmentTable",
        out_dir=tmp_path / "leaky_out",
    )
    assert pair_leaky["gfir_changed"] is False
    assert pair_leaky["reset_none_instances"] == 0

    iq = REPO_ROOT / "examples" / "issue_queue_2picker" / "issue_queue_2picker.py"
    pair_iq = compile_and_emit_sv_pair(
        [iq],
        source_root=iq.parent,
        top="issue_queue_2picker.IssueQueue2Picker",
        out_dir=tmp_path / "iq_out",
    )
    assert pair_iq["gfir_changed"] is False
    assert pair_iq["reset_none_instances"] == 0

    # 5. R4 with packed `@ac.struct` payload lowers cleanly to reset-free physical SV & C++.
    struct_tbl = tmp_path / "struct_tbl.py"
    struct_tbl.write_text(
        "import pycircuit as ac\n\n"
        "@ac.struct\n"
        "class Entry:\n"
        "    tag: ac.u8\n"
        "    val: ac.u16\n\n"
        "@ac.module\n"
        "def StructMaskedTable(flush: ac.u1, we: ac.u1, idx: ac.u3, tag: ac.u8, val: ac.u16) -> ac.u16:\n"
        "    seen: ac.bits[8] = 0\n"
        "    entries: ac.table[8, Entry] = Entry(tag=0, val=0)\n"
        "    hit = ((seen >> idx) & 1) != 0\n"
        "    e = entries[idx]\n"
        "    out = e.val if hit else 0\n\n"
        "    @ac.rule\n"
        "    def step() -> None:\n"
        "        if flush:\n"
        "            seen = 0\n"
        "        elif we:\n"
        "            one: ac.bits[8] = 1\n"
        "            seen = seen | (one << idx)\n"
        "            entries[idx] = Entry(tag=tag, val=val)\n\n"
        "    return out\n",
        encoding="utf-8",
    )
    pair_st = compile_and_emit_sv_pair(
        [struct_tbl],
        source_root=tmp_path,
        top="struct_tbl.StructMaskedTable",
        out_dir=tmp_path / "struct_tbl_out",
    )
    assert pair_st["gfir_changed"] is True
    assert pair_st["reset_none_instances"] == 1


def test_end_to_end_yosys_z3_and_iverilog_sv_gate(tmp_path: Path) -> None:
    if not _has_native_helpers():
        pytest.skip("native C++/MLIR helpers are not installed in this environment")
    tools = discover_sv_gate_tools(REPO_ROOT)
    if tools is None:
        pytest.skip("yosys and/or iverilog are not installed in this environment")

    assert SV_GATE_SCHEMA == "pycircuit-sv-formal-gate-v1"

    # 1. Real WSE-Lite Receive (R4: -2,048 synchronous-reset FFs)
    wse_dir = REPO_ROOT / "designs" / "wse" / "wse-lite" / "model"
    rx_pair = compile_and_emit_sv_pair(
        [wse_dir / "config.py", wse_dir / "types.py", wse_dir / "rx.py"],
        source_root=wse_dir,
        top="rx.Receive",
        out_dir=tmp_path / "wse_rx",
    )
    rx_before = Path(rx_pair["before_sv"])  # type: ignore[arg-type]
    rx_after = Path(rx_pair["after_sv"])  # type: ignore[arg-type]
    rx_audit = audit_yosys_gate_synthesis(rx_before, rx_after, tools)
    assert rx_audit["sync_reset_ff_delta"] == -2048
    assert rx_audit["unreset_ff_delta"] == 2048
    rx_proof = prove_yosys_smt2_inductive_refinement(rx_before, rx_after, tools)
    assert rx_proof["status"] == "PROVED"
    rx_fault = prove_sv_fault_injection_rejected(rx_before, rx_after, tools)
    assert rx_fault["detected"] is True
    rx_sim = run_iverilog_four_state_lockstep(rx_before, rx_after, tools, cycles=300)
    assert rx_sim["status"] == "PASS"

    # 2. Non-power-of-2 ShiftFifo(12, 24) (R2 modulo-12 wrap)
    f12 = tmp_path / "fifo12.py"
    f12.write_text(_render_shift_fifo_source(12, 24), encoding="utf-8")
    f12_pair = compile_and_emit_sv_pair(
        [f12],
        source_root=tmp_path,
        top="fifo12.ShiftFifo",
        out_dir=tmp_path / "fifo12_out",
    )
    f12_before = Path(f12_pair["before_sv"])  # type: ignore[arg-type]
    f12_after = Path(f12_pair["after_sv"])  # type: ignore[arg-type]
    f12_audit = audit_yosys_gate_synthesis(f12_before, f12_after, tools)
    assert int(f12_audit["sync_reset_ff_delta"]) < 0
    f12_proof = prove_yosys_smt2_inductive_refinement(f12_before, f12_after, tools)
    assert f12_proof["status"] == "PROVED"
    f12_fault = prove_sv_fault_injection_rejected(f12_before, f12_after, tools)
    assert f12_fault["detected"] is True
    f12_sim = run_iverilog_four_state_lockstep(f12_before, f12_after, tools, cycles=300)
    assert f12_sim["status"] == "PASS"

    # 3. Built-in `include/verilog/fifo.v` (`ac.queue` ring buffer primitive)
    for depth, policy in ((8, 0), (8, 1), (6, 1)):
        fifo_proof = verify_builtin_fifo_sv(
            tools, depth=depth, width=16, ready_policy=policy
        )
        assert fifo_proof["status"] == "PROVED"
