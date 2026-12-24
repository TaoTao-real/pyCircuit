"""Static schedule signoff and QF_UFBV router/mesh contract tests for WSE-Lite."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

WSE_ROOT = Path(__file__).resolve().parents[1]
TOOL_PATH = WSE_ROOT / "tools/verify_formal.py"
SPEC = importlib.util.spec_from_file_location("wse_lite_verify_formal", TOOL_PATH)
assert SPEC is not None and SPEC.loader is not None
verifier = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = verifier
SPEC.loader.exec_module(verifier)


def test_all_six_official_workloads_pass_static_signoff() -> None:
    results = verifier.verify_all_official_workloads(WSE_ROOT)
    names = [row["case"] for row in results]
    assert names == [
        "allreduce",
        "allreduce_overlap",
        "broadcast",
        "collectives",
        "ffn_allgather",
        "multicast",
    ]
    assert all(row["status"] == "PASS" for row in results)


def test_static_verifier_rejects_cyclic_routebits_and_window_collision(
    tmp_path: Path,
) -> None:
    # 2x2 cycle on nodes 0, 1, 8, 9 (P bits set on all four neighbors).
    cyclic_route = (2 << (2 * 0)) | (2 << (2 * 1)) | (2 << (2 * 8)) | (2 << (2 * 9)) | 1
    cyclic_dir = tmp_path / "cyclic_case"
    cyclic_dir.mkdir()
    (cyclic_dir / "workload.tsv").write_text(
        f"1 0 1 0 0 0x303 {cyclic_route:#x} 0 0x1000 1 52 52 52 0x1000 52\n",
        encoding="utf-8",
    )
    (cyclic_dir / "calreg.tsv").write_text(
        "load 1\n"
        "schedule 1 0x303 8 30\n"
        "window 0 9 1 0 1\n"
        "window 1 10 1 0 16\n"
        "window 8 10 1 0 2\n"
        "window 9 11 1 0 16\n",
        encoding="utf-8",
    )
    with pytest.raises(ValueError, match="cyclic routebits"):
        verifier.verify_workload_case(cyclic_dir)

    overlap_dir = tmp_path / "overlap_case"
    overlap_dir.mkdir()
    (overlap_dir / "workload.tsv").write_text(
        "1 0 1 0 0 0x3 0xb 0 0x1000 2 52 52 52 0x1000 104\n",
        encoding="utf-8",
    )
    (overlap_dir / "calreg.tsv").write_text(
        "load 1\n"
        "schedule 1 0x3 8 30\n"
        "window 0 9 2 0 1\n"
        "window 0 10 2 1 4\n"
        "window 1 10 2 0 16\n",
        encoding="utf-8",
    )
    with pytest.raises(ValueError, match="overlapping windows"):
        verifier.verify_workload_case(overlap_dir)


def test_router_and_mesh_ufbv_proofs_and_fault_rejection() -> None:
    pytest.importorskip("z3")
    clean = verifier.verify_router_and_mesh_ufbv()
    assert clean["passed"] is True
    assert clean["mesh_nodes"] == 40
    assert clean["mesh_channel_edges"] > 200

    buggy = verifier.verify_router_and_mesh_ufbv(inject_premature_multicast_pop=True)
    assert buggy["passed"] is False
    by_name = {row["name"]: row for row in buggy["obligations"]}
    assert by_name["physical_vc_router_no_premature_multicast_pop"]["status"] == "SAT"


def test_official_workloads_and_pertoken_decode_pass_cross_round_lifecycle(
    tmp_path: Path,
) -> None:
    pytest.importorskip("z3")
    if str(WSE_ROOT) not in sys.path:
        sys.path.insert(0, str(WSE_ROOT))
    from tools.pertoken import write_pertoken_case

    collective_cases = (
        "allreduce",
        "allreduce_overlap",
        "broadcast",
        "collectives",
        "ffn_allgather",
    )
    for name in collective_cases:
        res = verifier.verify_cross_round_memory_lifecycle(
            WSE_ROOT / "workloads" / name
        )
        assert res["passed"] is True, res

    # Upstream workloads/multicast intentionally patches 2x80B (stride 96) at 1024 in round 1
    # and reads 4x156B (stride 160) at 1024 in round 2 (reading unwritten gap byte 1104).
    mcast_lc = verifier.verify_cross_round_memory_lifecycle(
        WSE_ROOT / "workloads/multicast"
    )
    assert mcast_lc["passed"] is False
    assert mcast_lc["violations"][0]["node"] == 17
    assert mcast_lc["violations"][0]["round"] == 2

    pt_dir = tmp_path / "single_token_decode2"
    manifest = write_pertoken_case(pt_dir, layers=2, reload_interval=1)
    assert manifest["row_count"] == 1
    assert manifest["total_rounds"] == 14
    static_res = verifier.verify_workload_case(pt_dir)
    assert static_res["status"] == "PASS"

    clean_lc = verifier.verify_cross_round_memory_lifecycle(pt_dir)
    assert clean_lc["passed"] is True
    assert clean_lc["mode"] == "explicit_full_lifecycle"
    assert clean_lc["checked_final_outputs"] == 32

    faulty_lc = verifier.verify_cross_round_memory_lifecycle(
        pt_dir, inject_uninitialized_read_fault=True
    )
    assert faulty_lc["passed"] is False
    assert faulty_lc["violations"][0]["kind"] == "uninitialized_read"
    assert faulty_lc["violations"][0]["status"] == "SAT"


def test_wse_lite_4state_no_x_leak_simulation_admission_and_fail_closed() -> None:
    pytest.importorskip("z3")
    clean = verifier.verify_gfir_x_free_and_single_edge_admission(WSE_ROOT)
    assert clean["admission_granted"] is True
    assert clean["module_proof_count"] >= 9

    rejected = verifier.verify_gfir_x_free_and_single_edge_admission(
        WSE_ROOT, inject_x_leak_fault=True
    )
    assert rejected["admission_granted"] is False
    assert rejected["unlocks_profiles"] == []


def test_stage2_stage3_macrostep_and_non_interference_certificate() -> None:
    pytest.importorskip("z3")
    if str(WSE_ROOT) not in sys.path:
        sys.path.insert(0, str(WSE_ROOT))
    from tools.prove_macrostep_and_stage2 import generate_stage2_3_certificate

    cert = generate_stage2_3_certificate(WSE_ROOT)
    assert cert["certificate_valid"] is True
    assert len(cert["authorized_transforms"]) == 4
    assert all(bool(v) for v in cert["negative_falsifications"].values())
