"""Unit tests for ``pycircuit.formal`` contract primitives, Lean 4 cert, and NDF bridge."""

from __future__ import annotations

import hashlib
import json
import stat
from pathlib import Path

import pytest
from pycircuit._spec import check_spec
from pycircuit.formal import (
    AcyclicChannelLyapunovContract,
    ContractObligation,
    ContractProofReceipt,
    LinearTokenPoolContract,
    RingTableContract,
    ThermometerQueueContract,
    build_ndf_formal_evidence,
    export_run_stimulus,
    render_lean4_certificate,
    validate_ndf_formal_evidence,
    verify_lean4_certificate,
)

pytestmark = pytest.mark.unit


def _require_z3() -> None:
    pytest.importorskip("z3")


def test_thermometer_queue_contract_proves_valid_and_rejects_holey_insert() -> None:
    _require_z3()
    contract = ThermometerQueueContract(4, subject="IssueQueue4")
    receipt = contract.verify(clause_id="IQ-VER-001")
    assert receipt.passed
    assert [ob.name for ob in receipt.obligations] == [
        "thermometer_base_init",
        "thermometer_inductive_step",
    ]

    # Buggy step that inserts directly into slot 3 regardless of slot 0..2 occupancy.
    def buggy_step(z3_mod, curr, controls):
        return [curr[0], curr[1], curr[2], curr[3] | controls["in_valid"]]

    failed = contract.verify(step_fn=buggy_step, clause_id="IQ-VER-001")
    assert not failed.passed
    step_ob = failed.obligations[1]
    assert step_ob.status == "SAT"
    assert step_ob.witness is not None
    stimulus = export_run_stimulus(
        step_ob.witness,
        ports=("in_valid", "out0_ready", "out1_ready"),
        cycles=2,
    )
    assert len(stimulus) == 2
    assert stimulus[0]["active"] is True
    assert stimulus[0]["inputs"]["in_valid"] == 1


def test_ring_table_and_token_pool_contracts() -> None:
    _require_z3()
    ring = RingTableContract(5, subject="Rob32").verify(clause_id="ROB-VER-001")
    assert ring.passed
    assert ring.parameters["capacity"] == 32

    pool = LinearTokenPoolContract(8, subject="PrfFreeList8").verify(
        clause_id="PRF-VER-001"
    )
    assert pool.passed

    leaked = LinearTokenPoolContract(8, subject="PrfFreeList8Bug").verify(
        inject_leak=True, clause_id="PRF-VER-001"
    )
    assert not leaked.passed
    assert leaked.obligations[0].status == "SAT"


def test_acyclic_channel_lyapunov_and_lean4_certificate() -> None:
    _require_z3()
    edges = [("N_vc0", "E_vc0"), ("E_vc0", "local_vc0"), ("N_vc1", "S_vc1")]
    depths = {"N_vc0": 4, "E_vc0": 4, "local_vc0": 4, "N_vc1": 4, "S_vc1": 4}
    contract = AcyclicChannelLyapunovContract(edges, depths, subject="WseRouterSlice")
    acyclic, ranks = contract.topological_ranks()
    assert acyclic
    receipt = contract.verify(clause_id="WSE-VER-001")
    assert receipt.passed

    cert_text = render_lean4_certificate(
        receipt, channel_edges=edges, channel_ranks=ranks
    )
    assert "sorry" not in cert_text
    assert (
        "theorem candidateCert_verified : checkFormalCert candidateCert = true := rfl"
        in cert_text
    )
    meta = verify_lean4_certificate(
        receipt, channel_edges=edges, channel_ranks=ranks, require_lean=False
    )
    assert meta["certificate_lines"] > 25

    cyclic = AcyclicChannelLyapunovContract(
        [("q0", "q1"), ("q1", "q0")], {"q0": 4, "q1": 4}, subject="CyclicChannels"
    ).verify()
    assert not cyclic.passed
    with pytest.raises(ValueError, match="unverified receipt"):
        render_lean4_certificate(cyclic)


def test_lean4_rejects_unknown_or_vacuous_obligations() -> None:
    inconclusive = ContractProofReceipt(
        contract_kind="ring_table",
        subject="TimeoutCase",
        parameters={"index_width": 6},
        obligations=(
            ContractObligation(
                name="step",
                status="UNKNOWN",
                non_vacuous=True,
                elapsed_ms=10000.0,
                clause_id="ROB-VER-001",
            ),
        ),
    )
    assert not inconclusive.passed
    with pytest.raises(ValueError, match="unverified receipt"):
        render_lean4_certificate(inconclusive)


def _write_fake_ndf_cli(path: Path) -> Path:
    script = """#!/usr/bin/env python3
import json
import sys

args = sys.argv[1:]
if args == ["--machine-version"]:
    sys.stdout.write(json.dumps({"name": "ndf", "format_version": "0.2"}) + "\\n")
    raise SystemExit(0)

cmd = args[0]
if cmd == "export":
    out = args[args.index("--output") + 1]
    graph = {
        "nodes": [
            {
                "id": "ndf://demo/REQ-L1-001",
                "kind": "requirement",
                "refinement": "L1",
                "modality": "must",
                "status": "active",
                "source": {"path": "spec.md"},
            },
            {
                "id": "ndf://demo/REQ-L2-001",
                "kind": "requirement",
                "refinement": "L2",
                "modality": "must",
                "status": "draft",
                "source": {"path": "spec.md"},
            },
            {
                "id": "ndf://demo/VER-001",
                "kind": "verification",
                "refinement": "L3",
                "status": "draft",
                "source": {"path": "spec.md"},
            },
            {
                "id": "ndf://demo/VER-002",
                "kind": "verification",
                "refinement": "L3",
                "status": "draft",
                "source": {"path": "spec.md"},
            },
        ],
        "edges": [
            {"type": "refines", "source": "ndf://demo/REQ-L2-001", "target": "ndf://demo/REQ-L1-001"},
            {"type": "verifies", "source": "ndf://demo/VER-001", "target": "ndf://demo/REQ-L2-001"},
            {"type": "verifies", "source": "ndf://demo/VER-002", "target": "ndf://demo/REQ-L1-001"},
        ],
    }
    open(out, "w", encoding="utf-8").write(json.dumps(graph) + "\\n")
    sys.stdout.write(json.dumps({"schema_version": "0.1", "ok": True, "data": {}}) + "\\n")
elif cmd == "query":
    sys.stdout.write(
        json.dumps(
            {
                "schema_version": "0.1",
                "ok": True,
                "data": [{"id": "ndf://demo/REQ-L1-001", "status": "active"}],
            }
        )
        + "\\n"
    )
elif cmd == "report":
    sys.stdout.write(
        json.dumps({"schema_version": "0.1", "ok": True, "data": {"unverified": []}})
        + "\\n"
    )
else:
    if "--output" in args:
        open(args[args.index("--output") + 1], "w", encoding="utf-8").write("sqlite\\n")
    sys.stdout.write(json.dumps({"schema_version": "0.1", "ok": True, "data": {}}) + "\\n")
"""
    path.write_text(script, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return path


def test_spec_check_attaches_validated_formal_evidence_and_preserves_default(
    tmp_path: Path,
) -> None:
    project_dir = tmp_path / "project"
    project_dir.mkdir()
    (project_dir / "spec.md").write_text("# Spec\n", encoding="utf-8")
    model_py = (
        "# ndf: implements=REQ-L2-001\n"
        "def queue_model():\n"
        "    return 0\n\n"
        "# ndf: verifies=VER-001,VER-002\n"
        "def check_queue():\n"
        "    return True\n"
    )
    (project_dir / "model.py").write_text(model_py, encoding="utf-8")
    digest = hashlib.sha256(model_py.encode("utf-8")).hexdigest()
    fake_ndf = _write_fake_ndf_cli(tmp_path / "fake-ndf")

    # Omitting --formal-evidence preserves default NOT_RUN.
    plain = check_spec(str(project_dir), str(fake_ndf), str(tmp_path / "out-plain"))
    assert plain["status"] == "PASS"
    assert plain["semantic_validation"] == "NOT_RUN"
    assert "formal_evidence" not in plain

    partial_receipt = ContractProofReceipt(
        contract_kind="thermometer_queue",
        subject="QueueModel",
        parameters={"depth": 4},
        obligations=(
            ContractObligation(
                name="inductive_step",
                status="UNSAT",
                non_vacuous=True,
                elapsed_ms=2.5,
                clause_id="VER-001",
            ),
        ),
    )
    partial_json = tmp_path / "partial-evidence.json"
    partial_payload = build_ndf_formal_evidence(
        [partial_receipt], project="demo", source_sha256=digest
    )
    partial_json.write_text(json.dumps(partial_payload) + "\n", encoding="utf-8")
    partial_report = check_spec(
        str(project_dir),
        str(fake_ndf),
        str(tmp_path / "out-partial"),
        formal_evidence=str(partial_json),
    )
    assert partial_report["semantic_validation"] == "FORMAL_CONTRACTS_PARTIAL"
    assert partial_report["formal_evidence"]["unverified_clauses"] == [
        "ndf://demo/VER-002"
    ]

    second_receipt = ContractProofReceipt(
        contract_kind="ring_table",
        subject="QueueRing",
        parameters={"index_width": 2},
        obligations=(
            ContractObligation(
                name="ring_step",
                status="UNSAT",
                non_vacuous=True,
                elapsed_ms=1.2,
                clause_id="ndf://demo/VER-002",
            ),
        ),
    )
    full_json = tmp_path / "full-evidence.json"
    full_payload = build_ndf_formal_evidence(
        [partial_receipt, second_receipt],
        project="demo",
        source_sha256=digest,
        lean_verified=True,
    )
    full_json.write_text(json.dumps(full_payload) + "\n", encoding="utf-8")
    full_report = check_spec(
        str(project_dir),
        str(fake_ndf),
        str(tmp_path / "out-full"),
        formal_evidence=str(full_json),
    )
    assert full_report["semantic_validation"] == "FORMAL_CONTRACTS_VERIFIED"
    assert (tmp_path / "out-full" / "formal-evidence.json").is_file()

    # Unknown NDF clause must fail closed leaving INCOMPLETE receipt.
    bad_payload = dict(full_payload, verified_clauses=["ndf://demo/VER-999"])
    with pytest.raises(ValueError, match="does not match obligation clause bindings"):
        validate_ndf_formal_evidence(
            bad_payload,
            project="demo",
            known_verification_clauses={"ndf://demo/VER-001", "ndf://demo/VER-002"},
        )
