"""Zero-sorry Lean 4 proof-certificate rendering and optional kernel invocation."""

from __future__ import annotations

import shutil
import subprocess
import tempfile
from collections.abc import Mapping, Sequence
from pathlib import Path

from .contracts import ContractProofReceipt


def _lean_solver_tag(status: str) -> str:
    if status == "UNSAT":
        return "SolverResult.unsat"
    if status == "SAT":
        return "SolverResult.sat"
    return "SolverResult.unknown"


def render_lean4_certificate(
    receipt: ContractProofReceipt,
    *,
    channel_edges: Sequence[tuple[str, str]] = (),
    channel_ranks: Mapping[str, int] | None = None,
) -> str:
    """Render a standalone, sorry-free Lean 4 certificate for a verified receipt."""

    if not receipt.passed:
        raise ValueError(
            "cannot render a sound Lean 4 certificate for an unverified receipt"
        )
    edge_rows: list[str] = []
    if channel_edges:
        if channel_ranks is None:
            raise ValueError(
                "channel_ranks is required when channel_edges is non-empty"
            )
        for src, dst in channel_edges:
            if src not in channel_ranks or dst not in channel_ranks:
                raise ValueError(f"missing topological rank for edge {src} -> {dst}")
            if channel_ranks[src] >= channel_ranks[dst]:
                raise ValueError(
                    f"channel edge {src} -> {dst} violates strict topological rank"
                )
            src_r = channel_ranks[src]
            dst_r = channel_ranks[dst]
            edge_rows.append(f"  {{ srcRank := {src_r}, dstRank := {dst_r} }}")

    ob_rows: list[str] = []
    for item in receipt.obligations:
        tag = _lean_solver_tag(item.status)
        nv = "true" if item.non_vacuous else "false"
        ob_rows.append(
            f'  {{ name := "{item.name}", status := {tag}, nonVacuous := {nv} }}'
        )
    ob_block = ",\n".join(ob_rows)
    edge_block = ",\n".join(edge_rows)
    edges_literal = "[]" if not edge_rows else f"[\n{edge_block}\n]"

    return f"""-- Auto-generated axiom-free Lean 4 certificate for pycircuit.formal
set_option maxRecDepth 8192

inductive SolverResult where
  | unsat
  | sat
  | unknown
  deriving DecidableEq, Repr

structure ObligationCert where
  name : String
  status : SolverResult
  nonVacuous : Bool
  deriving Repr

structure ChannelRankEdge where
  srcRank : Nat
  dstRank : Nat
  deriving Repr

structure FormalReceiptCert where
  subject : String
  obligations : List ObligationCert
  channelEdges : List ChannelRankEdge
  deriving Repr

def checkObligation (o : ObligationCert) : Bool :=
  (o.status == SolverResult.unsat) && o.nonVacuous

def checkChannelEdge (e : ChannelRankEdge) : Bool :=
  decide (e.srcRank < e.dstRank)

def checkFormalCert (c : FormalReceiptCert) : Bool :=
  (!c.obligations.isEmpty) &&
  c.obligations.all checkObligation &&
  c.channelEdges.all checkChannelEdge

theorem checkFormalCert_sound (c : FormalReceiptCert)
    (h : checkFormalCert c = true) :
    c.obligations ≠ [] := by
  unfold checkFormalCert at h
  simp [Bool.and_eq_true] at h
  exact h.1.1

def candidateCert : FormalReceiptCert := {{
  subject := "{receipt.subject}",
  obligations := [
{ob_block}
  ],
  channelEdges := {edges_literal}
}}

theorem candidateCert_verified : checkFormalCert candidateCert = true := rfl
"""


def verify_lean4_certificate(
    receipt: ContractProofReceipt,
    *,
    channel_edges: Sequence[tuple[str, str]] = (),
    channel_ranks: Mapping[str, int] | None = None,
    lean_executable: str | None = None,
    require_lean: bool = False,
) -> dict[str, object]:
    """Render and optionally type-check the Lean 4 certificate with ``lean``."""

    source = render_lean4_certificate(
        receipt, channel_edges=channel_edges, channel_ranks=channel_ranks
    )
    if "sorry" in source or "axiom " in source:
        raise ValueError("generated Lean 4 certificate contains forbidden axioms")

    resolved = (
        shutil.which(lean_executable)
        if lean_executable is not None
        else shutil.which("lean")
    )
    if resolved is None:
        if require_lean:
            raise RuntimeError("Lean 4 executable not found on PATH")
        return {
            "lean_checked": False,
            "lean_executable": None,
            "certificate_lines": len(source.splitlines()),
        }

    with tempfile.TemporaryDirectory(prefix="pycircuit-lean-") as tmp:
        cert_path = Path(tmp) / "FormalReceiptCert.lean"
        cert_path.write_text(source, encoding="utf-8")
        completed = subprocess.run(
            [resolved, str(cert_path)],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        if completed.returncode != 0:
            detail = (completed.stderr or completed.stdout).strip()
            raise ValueError(f"Lean 4 kernel rejected certificate: {detail}")

    return {
        "lean_checked": True,
        "lean_executable": resolved,
        "certificate_lines": len(source.splitlines()),
    }
