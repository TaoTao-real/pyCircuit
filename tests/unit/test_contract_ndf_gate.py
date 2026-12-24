"""Unit tests for opt-in ``contract={...}`` decorators and NDF 0.2 ``spec-check`` gating."""

from __future__ import annotations

import hashlib
import inspect
import json
from pathlib import Path

import pycircuit as ac
import pytest
from pycircuit._spec import check_spec
from pycircuit.formal import (
    apply_verified_stateful_rewrites,
    build_ndf_formal_evidence,
    extract_module_step_graph,
    rewrite_session_to_contract_receipt,
)
from pycircuit.formal.__main__ import _render_shift_fifo_source, _write_mock_ndf_cli

pytestmark = pytest.mark.unit


def test_opt_in_contract_decorator_non_interference_and_validation(
    tmp_path: Path,
) -> None:
    # Public decorators accept keyword-only `contract=None` while preserving compile-only stub behavior.
    for dec_fn in (ac.module, ac.rule, ac.method):
        sig = inspect.signature(dec_fn)
        assert "contract" in sig.parameters
        assert sig.parameters["contract"].kind is inspect.Parameter.KEYWORD_ONLY
        assert sig.parameters["contract"].default is None

    with pytest.raises(RuntimeError, match="pycircuit compile"):

        @ac.module(contract={"rewrite_policy": "lockstep", "notes": "pure metadata"})
        def _dummy_mod() -> None:
            return None

    plain_file = tmp_path / "plain.py"
    plain_file.write_text(_render_shift_fifo_source(8, 16), encoding="utf-8")
    g_plain = extract_module_step_graph(plain_file, four_state=True)
    assert g_plain.contracts == {}

    contract_file = tmp_path / "with_contract.py"
    contract_file.write_text(
        _render_shift_fifo_source(
            8,
            16,
            contract_literal=(
                "contract={"
                "'ndf_implements': ['REQ-L2-001'], "
                "'ndf_options': ['OPT-RING-001'], "
                "'rewrite_policy': 'lockstep', "
                "'invariants': ['count <= 8']"
                "}"
            ),
        ),
        encoding="utf-8",
    )
    g_contract = extract_module_step_graph(contract_file, four_state=True)
    assert "module" in g_contract.contracts
    assert g_contract.contracts["module"]["rewrite_policy"] == "lockstep"

    # Observation-cone non-interference: hardware digests & cones are bit-for-bit identical!
    assert g_contract.subgraph_digest == g_plain.subgraph_digest
    assert g_contract.cone_digests == g_plain.cone_digests
    assert g_contract.transitive_cone_digests == g_plain.transitive_cone_digests

    # Invalid rewrite_policy fails closed.
    bad_policy = tmp_path / "bad_policy.py"
    bad_policy.write_text(
        _render_shift_fifo_source(
            8, 16, contract_literal="contract={'rewrite_policy': 'yolo'}"
        ),
        encoding="utf-8",
    )
    with pytest.raises(ValueError, match="invalid rewrite_policy"):
        extract_module_step_graph(bad_policy, four_state=True)

    # Unknown contract key fails closed.
    bad_key = tmp_path / "bad_key.py"
    bad_key.write_text(
        _render_shift_fifo_source(
            8, 16, contract_literal="contract={'unknown_key': 123}"
        ),
        encoding="utf-8",
    )
    with pytest.raises(ValueError, match="unsupported contract keys"):
        extract_module_step_graph(bad_key, four_state=True)


def test_contract_ndf_spec_check_traceability_and_forbid_policy_gate(
    tmp_path: Path,
) -> None:
    pytest.importorskip("z3")
    ndf_bin = _write_mock_ndf_cli(tmp_path / "fake_ndf")

    # 1. Pure `contract={...}` NDF bindings (zero `# ndf:` comments!) + `# ndf:` hybrid.
    proj = tmp_path / "proj_pure_contract"
    proj.mkdir()
    (proj / "spec.md").write_text("# Spec\n", encoding="utf-8")
    fifo_code = _render_shift_fifo_source(
        8,
        16,
        contract_literal=(
            "contract={"
            "'ndf_implements': ['REQ-L2-001'], "
            "'ndf_options': ['OPT-RING-001'], "
            "'rewrite_policy': 'lockstep'"
            "}"
        ),
    ) + (
        "\n@ac.module(contract={'ndf_verifies': ['VER-001']})\n"
        "def VerifyHarness(clk_en: ac.u1) -> ac.u1:\n"
        "    @ac.rule\n"
        "    def tick() -> ac.u1:\n"
        "        return clk_en\n"
        "    return tick\n"
    )
    (proj / "fifo.py").write_text(fifo_code, encoding="utf-8")

    graph = extract_module_step_graph(
        proj / "fifo.py", module_name="ShiftFifo", four_state=True
    )
    session = apply_verified_stateful_rewrites(graph, subject="ShiftFifo")
    assert session.applied_count == 1

    ev = build_ndf_formal_evidence(
        [rewrite_session_to_contract_receipt(session, clause_id="VER-001")],
        project="fifodemo",
        source_sha256=hashlib.sha256(fifo_code.encode("utf-8")).hexdigest(),
        lean_verified=True,
        stateful_rewrites=[session],
    )
    ev_path = tmp_path / "evidence.json"
    ev_path.write_text(json.dumps(ev, indent=2) + "\n", encoding="utf-8")

    report = check_spec(
        str(proj),
        str(ndf_bin),
        str(tmp_path / "out_ok"),
        formal_evidence=str(ev_path),
    )
    assert report["status"] == "PASS"
    assert report["semantic_validation"] == "FORMAL_CONTRACTS_VERIFIED"
    assert report["formal_evidence"]["applied_stateful_rewrites"] == 1
    assert len(report["contracts"]) == 2

    # 2. Unknown ndf_options clause fails closed.
    proj_bad_opt = tmp_path / "proj_bad_opt"
    proj_bad_opt.mkdir()
    (proj_bad_opt / "spec.md").write_text("# Spec\n", encoding="utf-8")
    (proj_bad_opt / "fifo.py").write_text(
        fifo_code.replace("OPT-RING-001", "OPT-DOES-NOT-EXIST"), encoding="utf-8"
    )
    with pytest.raises(ValueError, match="unknown option clause"):
        check_spec(str(proj_bad_opt), str(ndf_bin), str(tmp_path / "out_bad_opt"))

    # 3. Unverified contract `assumes` without `--formal-evidence` fails closed.
    proj_assumes = tmp_path / "proj_assumes"
    proj_assumes.mkdir()
    (proj_assumes / "spec.md").write_text("# Spec\n", encoding="utf-8")
    (proj_assumes / "fifo.py").write_text(
        fifo_code.replace(
            "'rewrite_policy': 'lockstep'",
            "'rewrite_policy': 'lockstep', 'assumes': ['in_valid_known']",
        ),
        encoding="utf-8",
    )
    with pytest.raises(ValueError, match="contract assumes requires --formal-evidence"):
        check_spec(str(proj_assumes), str(ndf_bin), str(tmp_path / "out_assumes"))

    # 4. `rewrite_policy='forbid'` blocks apply_verified_stateful_rewrites AND
    # fails closed if formal-evidence.json reports an applied rewrite on that target!
    proj_forbid = tmp_path / "proj_forbid"
    proj_forbid.mkdir()
    (proj_forbid / "spec.md").write_text("# Spec\n", encoding="utf-8")
    (proj_forbid / "fifo.py").write_text(
        fifo_code.replace("'lockstep'", "'forbid'"), encoding="utf-8"
    )
    g_forbid = extract_module_step_graph(
        proj_forbid / "fifo.py", module_name="ShiftFifo", four_state=True
    )
    s_forbid = apply_verified_stateful_rewrites(g_forbid, subject="ShiftFifo")
    assert s_forbid.applied_count == 0
    assert s_forbid.entries[0].status == "REJECTED_CONTRACT"
    assert s_forbid.entries[0].reason_code == "REWRITE_FORBIDDEN_BY_CONTRACT"

    with pytest.raises(ValueError, match="rewrite_policy='forbid'"):
        check_spec(
            str(proj_forbid),
            str(ndf_bin),
            str(tmp_path / "out_forbid"),
            formal_evidence=str(ev_path),
        )
