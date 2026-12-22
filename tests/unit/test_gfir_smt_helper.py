"""Unit tests for private ``pycircuit-gfir-smt`` helper resolution and invocation."""

from __future__ import annotations

import json
import os
import stat
from pathlib import Path

import pytest
from pycircuit import _native_verify
from pycircuit._publication import _PublicationError

pytestmark = pytest.mark.unit


def _write_fake_helper(path: Path, body: str) -> Path:
    path.write_text("#!/usr/bin/env python3\n" + body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return path


def test_export_gfir_smt_resolves_override_and_writes_graph(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    helper = _write_fake_helper(
        tmp_path / "fake-gfir-smt",
        """\
import json
import sys
from pathlib import Path

args = sys.argv[1:]
design = Path(args[0]).read_text(encoding="utf-8")
if "00000x11" in design:
    sys.stderr.write("SMT does not abstract X/Z constants\\n")
    raise SystemExit(1)
if len(args) == 3 and args[1] == "--graph":
    Path(args[2]).write_text(
        json.dumps(
            {
                "init": {"r": "00000011"},
                "next": {"r": "v0"},
                "outputs": {"old": "q_r"},
                "state_groups": {"slot*_data": ["slot0_data", "slot1_data"]},
                "payload_only_inputs": ["payload"],
            }
        )
        + "\\n",
        encoding="utf-8",
    )
sys.stdout.write("(set-logic QF_BV)\\n(declare-fun q_r () (_ BitVec 8))\\n")
""",
    )
    monkeypatch.setenv("PYCIRCUIT_GFIR_SMT", str(helper))
    assert _native_verify.native_helper("gfir-smt") == helper

    design = tmp_path / "step.mlir"
    design.write_text("// known constant 00000011\n", encoding="utf-8")
    graph = tmp_path / "graph.json"
    smt = _native_verify.export_gfir_smt(design, graph_out=graph)
    assert "(set-logic QF_BV)" in smt
    payload = json.loads(graph.read_text(encoding="utf-8"))
    assert payload["state_groups"] == {"slot*_data": ["slot0_data", "slot1_data"]}
    assert payload["payload_only_inputs"] == ["payload"]

    design.write_text("// unknown constant 00000x11\n", encoding="utf-8")
    with pytest.raises(
        _PublicationError,
        match="structured GFIR SMT export failed: SMT does not abstract X/Z constants",
    ):
        _native_verify.export_gfir_smt(design, graph_out=graph)
    # Failed export must leave the prior sidecar graph intact.
    assert json.loads(graph.read_text(encoding="utf-8")) == payload


def test_native_helper_rejects_missing_gfir_smt_override(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    missing = tmp_path / "does-not-exist"
    monkeypatch.setenv("PYCIRCUIT_GFIR_SMT", os.fspath(missing))
    with pytest.raises(
        _PublicationError, match="PYCIRCUIT_GFIR_SMT does not name a file"
    ):
        _native_verify.native_helper("gfir-smt")
