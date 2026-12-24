"""Unit and falsification tests for guarded stateful GFIR rewrites and UseSiteChecker."""

from __future__ import annotations

import re
from pathlib import Path

import pytest
from pycircuit.formal import (
    ReceiptLockStore,
    apply_verified_stateful_rewrites,
    extract_module_step_graph,
    load_rule_pack,
)
from pycircuit.formal.__main__ import _render_shift_fifo_source, run_four_act_demo

ROOT = Path(__file__).resolve().parents[2]
pytestmark = pytest.mark.unit


def _require_z3() -> None:
    pytest.importorskip("z3")


def test_rule_pack_manifest_and_lean_provenance() -> None:
    manifest = load_rule_pack()
    assert len(manifest.sha256) == 64
    assert set(manifest.rules) == {
        "shift_to_ring_fifo",
        "mask_isolated_unreset_table",
    }
    assert (
        manifest.rules["shift_to_ring_fifo"]["lean_theorem"]
        == "PycHwModel.Rules.shift_to_ring_refines"
    )
    assert (
        manifest.rules["mask_isolated_unreset_table"]["lean_theorem"]
        == "PycHwModel.Rules.mask_isolated_table_refines"
    )

    lean_root = ROOT / "formal-model"
    assert (lean_root / "lakefile.lean").is_file()
    lean_files = sorted((lean_root / "PycHwModel").rglob("*.lean"))
    assert len(lean_files) >= 4
    token_re = re.compile(r"\b(sorry|axiom|admit)\b")
    for lf in lean_files:
        stripped_lines = [
            line.split("--", 1)[0]
            for line in lf.read_text(encoding="utf-8").splitlines()
        ]
        assert (
            token_re.search("\n".join(stripped_lines)) is None
        ), f"forbidden token in {lf}"


def test_r2_shift_to_ring_multi_instance_reuse_and_cost_model(tmp_path: Path) -> None:
    _require_z3()

    # Instance 1: (N=8, W=16) passes under 'balanced', rejected under 'fmax' (ASAP7 cutoff).
    src_8x16 = tmp_path / "fifo_8x16.py"
    src_8x16.write_text(_render_shift_fifo_source(8, 16), encoding="utf-8")
    g_8x16 = extract_module_step_graph(src_8x16, four_state=True)

    res_8_bal = apply_verified_stateful_rewrites(
        g_8x16, subject="Fifo8x16", optimization_goal="balanced"
    )
    assert res_8_bal.applied_count == 1
    assert res_8_bal.entries[0].status == "VERIFIED_APPLIED"
    assert res_8_bal.final_graph.tables["ring_mem"]["init_bits"] == "x" * 16

    res_8_fmax = apply_verified_stateful_rewrites(
        g_8x16, subject="Fifo8x16", optimization_goal="fmax"
    )
    assert res_8_fmax.applied_count == 0
    assert res_8_fmax.entries[0].status == "REJECTED_COST_MODEL"
    assert res_8_fmax.entries[0].reason_code == "COST_MODEL_UNPROFITABLE"

    # Instance 2: (N=16, W=32) passes under 'fmax' (+14.9% ASAP7 Fmax point).
    src_16x32 = tmp_path / "fifo_16x32.py"
    src_16x32.write_text(_render_shift_fifo_source(16, 32), encoding="utf-8")
    g_16x32 = extract_module_step_graph(src_16x32, four_state=True)
    res_16 = apply_verified_stateful_rewrites(
        g_16x32, subject="Fifo16x32", optimization_goal="fmax"
    )
    assert res_16.applied_count == 1
    assert res_16.entries[0].status == "VERIFIED_APPLIED"
    assert "ring_mem" in res_16.final_graph.tables

    # Instance 3: Non-power-of-2 depth (N=12, W=24) exercises modulo-12 wraparound.
    src_12x24 = tmp_path / "fifo_12x24.py"
    src_12x24.write_text(_render_shift_fifo_source(12, 24), encoding="utf-8")
    g_12x24 = extract_module_step_graph(src_12x24, four_state=True)
    res_12 = apply_verified_stateful_rewrites(
        g_12x24, subject="Fifo12x24", optimization_goal="balanced"
    )
    assert res_12.applied_count == 1
    assert res_12.entries[0].parameters == {"N": 12, "W": 24}


def test_r4_mask_isolated_table_multi_instance_and_real_wse_lite_rx(
    tmp_path: Path,
) -> None:
    _require_z3()

    # Instance 1: Real unmodified WSE-Lite Receive (designs/wse/wse-lite/model/rx.py).
    rx_path = ROOT / "designs" / "wse" / "wse-lite" / "model" / "rx.py"
    rx_graph = extract_module_step_graph(
        rx_path, source_root=rx_path.parent, four_state=True
    )
    rx_res = apply_verified_stateful_rewrites(rx_graph, subject="WseLiteReceive")
    assert rx_res.applied_count == 1
    assert rx_res.entries[0].rule_id == "mask_isolated_unreset_table"
    assert rx_res.entries[0].parameters == {"N": 64, "W": 32}
    assert rx_res.final_graph.tables["next_segment"]["init_bits"] == "x" * 32

    # Instance 2: Synchronous splat-flushed table (`tbl = 0` + `valid_mask = 0` on flush).
    splat_src = tmp_path / "epoch_flush_table.py"
    splat_src.write_text(
        "import pycircuit as ac\n\n"
        "@ac.module\n"
        "def EpochFlushTable(\n"
        "    flush: ac.u1,\n"
        "    we: ac.u1,\n"
        "    idx: ac.u3,\n"
        "    wdata: ac.u32,\n"
        "    ridx: ac.u3,\n"
        ") -> ac.u32:\n"
        "    valid_mask: ac.bits[8] = 0\n"
        "    payloads = ac.table[8, ac.u32](init=0)\n"
        "    hit = ((valid_mask >> ridx) & 1) != 0\n"
        "    rdata = payloads[ridx] if hit else 0\n\n"
        "    @ac.rule\n"
        "    def step() -> None:\n"
        "        if flush:\n"
        "            valid_mask = 0\n"
        "            payloads = 0\n"
        "        elif we:\n"
        "            one: ac.bits[8] = 1\n"
        "            valid_mask = valid_mask | (one << idx)\n"
        "            payloads[idx] = wdata\n\n"
        "    return rdata\n",
        encoding="utf-8",
    )
    g_splat = extract_module_step_graph(splat_src, four_state=True)
    assert any(
        str(m["op"]) == "table_const" for m in g_splat.nodes.values()
    ), "expected table_const splat clear before R4 rewrite"
    res_splat = apply_verified_stateful_rewrites(g_splat, subject="EpochFlushTable")
    assert res_splat.applied_count == 1
    assert res_splat.final_graph.tables["payloads"]["init_bits"] == "x" * 32
    assert not any(
        str(m["op"]) == "table_const" for m in res_splat.final_graph.nodes.values()
    ), "R4 must eliminate synchronous full-table splat clear mux"

    # Instance 3: Struct-valued masked table (`ac.table[16, TagValue]`).
    struct_tbl_src = tmp_path / "struct_masked_table.py"
    struct_tbl_src.write_text(
        "import pycircuit as ac\n\n"
        "@ac.struct\n"
        "class TagValue:\n"
        "    tag: ac.u8\n"
        "    val: ac.u16\n\n"
        "@ac.module\n"
        "def StructMaskedTable(\n"
        "    clear: ac.u1,\n"
        "    we: ac.u1,\n"
        "    addr: ac.u4,\n"
        "    tag_in: ac.u8,\n"
        "    val_in: ac.u16,\n"
        ") -> ac.u16:\n"
        "    present: ac.bits[16] = 0\n"
        "    entries: ac.table[16, TagValue] = 0\n"
        "    entry = entries[addr]\n"
        "    is_valid = ((present >> addr) & 1) != 0\n"
        "    out_val = entry.val if is_valid else 0\n\n"
        "    @ac.rule\n"
        "    def step() -> None:\n"
        "        if clear:\n"
        "            present = 0\n"
        "        elif we:\n"
        "            one: ac.bits[16] = 1\n"
        "            present = present | (one << addr)\n"
        "            entries[addr] = TagValue(tag=tag_in, val=val_in)\n\n"
        "    return out_val\n",
        encoding="utf-8",
    )
    g_struct = extract_module_step_graph(struct_tbl_src, four_state=True)
    res_struct = apply_verified_stateful_rewrites(g_struct, subject="StructMaskedTable")
    assert res_struct.applied_count == 1
    assert res_struct.entries[0].parameters == {"N": 16, "W": 24}


def test_negative_rejection_matrix_100_percent_fail_closed(tmp_path: Path) -> None:
    _require_z3()

    # Negative 1: Real IssueQueue2Picker (dual-slot read/shift violates fifo_head_read_only).
    iq_path = ROOT / "examples" / "issue_queue_2picker" / "issue_queue_2picker.py"
    iq_graph = extract_module_step_graph(iq_path, four_state=True)
    iq_res = apply_verified_stateful_rewrites(
        iq_graph, subject="IssueQueue2Picker", ignore_cost_model=True
    )
    assert iq_res.applied_count == 0
    assert iq_res.entries[0].status == "REJECTED_PRECONDITION"
    assert iq_res.entries[0].reason_code == "STRUCTURAL_PRECONDITION_FAILED"
    assert iq_res.entries[0].offending_span is not None
    assert iq_res.entries[0].offending_span.line > 30

    # Negative 2: Unguarded overflow push (`push = in_valid` without full check).
    overflow_src = tmp_path / "overflow_fifo.py"
    good_text = _render_shift_fifo_source(8, 8)
    buggy_overflow_text = good_text.replace(
        "push = in_valid & in_ready", "push = in_valid"
    )
    overflow_src.write_text(buggy_overflow_text, encoding="utf-8")
    g_ovf = extract_module_step_graph(overflow_src, four_state=True)
    ovf_res = apply_verified_stateful_rewrites(g_ovf, subject="OverflowFifo")
    assert ovf_res.applied_count == 0
    assert ovf_res.entries[0].status == "REJECTED_PRECONDITION"
    assert ovf_res.entries[0].reason_code == "SEMANTIC_PRECONDITION_FAILED"
    failed_obs = [ob for ob in ovf_res.entries[0].obligations if ob.status == "FAILED"]
    assert failed_obs and failed_obs[0].counterexample is not None

    # Negative 3a: Completely unguarded Table read (caught by Stage 1 with span).
    raw_read_src = tmp_path / "raw_unmasked_table.py"
    raw_read_src.write_text(
        "import pycircuit as ac\n\n"
        "@ac.module\n"
        "def RawReadTable(we: ac.u1, idx: ac.u3, din: ac.u16) -> ac.u16:\n"
        "    seen: ac.bits[8] = 0\n"
        "    tbl: ac.table[8, ac.u16] = 0\n"
        "    out = tbl[idx]\n\n"
        "    @ac.rule\n"
        "    def step() -> None:\n"
        "        if we:\n"
        "            one: ac.bits[8] = 1\n"
        "            seen = seen | (one << idx)\n"
        "            tbl[idx] = din\n\n"
        "    return out\n",
        encoding="utf-8",
    )
    g_raw = extract_module_step_graph(raw_read_src, four_state=True)
    raw_res = apply_verified_stateful_rewrites(g_raw, subject="RawReadTable")
    assert raw_res.applied_count == 0
    assert raw_res.entries[0].status == "REJECTED_PRECONDITION"
    assert raw_res.entries[0].offending_span is not None

    # Negative 3b: Subtle wrong-bit mask bug leaking 4-state X (caught by Stage 3 4-state miter!).
    wrong_mask_src = tmp_path / "wrong_bit_mask.py"
    wrong_mask_src.write_text(
        _render_shift_fifo_source(8, 16, unmasked_table_bug=True), encoding="utf-8"
    )
    g_wrong = extract_module_step_graph(wrong_mask_src, four_state=True)
    wrong_res = apply_verified_stateful_rewrites(g_wrong, subject="WrongBitMask")
    assert wrong_res.applied_count == 0
    assert wrong_res.entries[0].status == "REJECTED_MITER"
    assert wrong_res.entries[0].reason_code == "TRANSLATION_VALIDATION_FAILED"

    # Negative 4: Witness-corrupted RingQueue pointer wraparound bug (caught by Stage 3 miter!).
    good_fifo_src = tmp_path / "good_fifo_8x8.py"
    good_fifo_src.write_text(good_text, encoding="utf-8")
    g_good = extract_module_step_graph(good_fifo_src, four_state=True)
    corrupt_res = apply_verified_stateful_rewrites(
        g_good, subject="CorruptedWrap", _inject_r2_wrap_bug=True
    )
    assert corrupt_res.applied_count == 0
    assert corrupt_res.entries[0].status == "REJECTED_MITER"
    assert corrupt_res.entries[0].reason_code == "TRANSLATION_VALIDATION_FAILED"


def test_receipt_lock_sub_5ms_hit_and_transitive_state_invalidation(
    tmp_path: Path,
) -> None:
    _require_z3()
    lock_path = tmp_path / "receipt.lock"

    src_v1 = (
        "import pycircuit as ac\n\n"
        "@ac.module\n"
        "def UpstreamDrivenTable(\n"
        "    begin: ac.u1,\n"
        "    step_en: ac.u1,\n"
        "    din: ac.u16,\n"
        ") -> ac.u16:\n"
        "    ptr: ac.u3 = 0\n"
        "    seen: ac.bits[8] = 0\n"
        "    tbl: ac.table[8, ac.u16] = 0\n"
        "    hit = ((seen >> ptr) & 1) != 0\n"
        "    out = tbl[ptr] if hit else 0\n\n"
        "    @ac.rule\n"
        "    def step() -> None:\n"
        "        if begin:\n"
        "            seen = 0\n"
        "            ptr = 0\n"
        "        elif step_en:\n"
        "            one: ac.bits[8] = 1\n"
        "            seen = seen | (one << ptr)\n"
        "            tbl[ptr] = din\n"
        "            ptr = ptr + 1\n\n"
        "    return out\n"
    )
    f_mod = tmp_path / "mod.py"
    f_mod.write_text(src_v1, encoding="utf-8")
    g_v1 = extract_module_step_graph(f_mod, four_state=True)

    cold = apply_verified_stateful_rewrites(
        g_v1, subject="UpstreamDrivenTable", receipt_lock_path=lock_path
    )
    assert cold.entries[0].status == "VERIFIED_APPLIED"
    assert not cold.entries[0].cache_hit
    assert len(ReceiptLockStore.load(lock_path).entries) == 1

    warm = apply_verified_stateful_rewrites(
        g_v1, subject="UpstreamDrivenTable", receipt_lock_path=lock_path
    )
    assert warm.entries[0].status == "VERIFIED_CACHED"
    assert warm.entries[0].cache_hit
    assert warm.entries[0].elapsed_ms < 5.0

    # Mutate ONLY upstream state `ptr = ptr + 2` (without touching `tbl` or `seen` syntax!).
    # Transitive fixed-point digest MUST invalidate the cached receipt automatically!
    src_v2 = src_v1.replace("ptr = ptr + 1", "ptr = ptr + 2")
    f_mod.write_text(src_v2, encoding="utf-8")
    g_v2 = extract_module_step_graph(f_mod, four_state=True)
    assert g_v2.cone_digests["state:tbl"] == g_v1.cone_digests["state:tbl"]
    assert g_v2.transitive_digest_for("state:tbl") != g_v1.transitive_digest_for(
        "state:tbl"
    )

    after_upstream_edit = apply_verified_stateful_rewrites(
        g_v2, subject="UpstreamDrivenTable", receipt_lock_path=lock_path
    )
    assert after_upstream_edit.entries[0].status == "VERIFIED_APPLIED"
    assert not after_upstream_edit.entries[0].cache_hit


def test_four_act_flagship_demo_completes_under_15s() -> None:
    _require_z3()
    summary = run_four_act_demo(repo_root=ROOT)
    assert summary["llm_calls"] == 0
    assert summary["lean_runtime_invocations"] == 0
    assert float(summary["total_elapsed_ms"]) < 15000.0  # type: ignore[arg-type]

    act1 = summary["act1_verified_reuse_and_cache"]  # type: ignore[assignment]
    assert act1["wse_lite_rx_r4_status"] == "VERIFIED_APPLIED"  # type: ignore[index]
    assert act1["shift_fifo_16x32_r2_cold_status"] == "VERIFIED_APPLIED"  # type: ignore[index]
    assert act1["shift_fifo_16x32_r2_warm_status"] == "VERIFIED_CACHED"  # type: ignore[index]
    assert float(act1["shift_fifo_16x32_r2_warm_elapsed_ms"]) < 5.0  # type: ignore[index]

    act2 = summary["act2_fail_closed_rejections"]  # type: ignore[assignment]
    assert act2["issue_queue_2picker"]["status"] == "REJECTED_PRECONDITION"  # type: ignore[index]
    assert act2["leaky_four_state_x_table"]["status"] == "REJECTED_MITER"  # type: ignore[index]
    assert act2["corrupted_ring_pointer_wrap"]["status"] == "REJECTED_MITER"  # type: ignore[index]

    act3 = summary["act3_contract_and_ndf_spec_check"]  # type: ignore[assignment]
    assert act3["lockstep_spec_check_status"] == "PASS"  # type: ignore[index]
    assert act3["lockstep_semantic_validation"] == "FORMAL_CONTRACTS_VERIFIED"  # type: ignore[index]
    assert act3["forbid_rewrite_status"] == "REJECTED_CONTRACT"  # type: ignore[index]
    assert act3["forbid_tampered_evidence_rejected"] is True  # type: ignore[index]
