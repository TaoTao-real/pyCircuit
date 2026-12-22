"""NDF verification-clause formal evidence export and fail-closed validation."""

from __future__ import annotations

import re
from collections.abc import Mapping, Sequence

from .contracts import ContractProofReceipt

FORMAL_EVIDENCE_SCHEMA = "pycircuit-formal-evidence-v1"
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


def _qualify_clause(project: str, clause_id: str) -> str:
    if clause_id.startswith("ndf://"):
        return clause_id
    return f"ndf://{project}/{clause_id}"


def build_ndf_formal_evidence(
    receipts: Sequence[ContractProofReceipt],
    *,
    project: str,
    source_sha256: str,
    lean_verified: bool = False,
) -> dict[str, object]:
    """Serialize verified contract receipts as NDF-linked behavioral evidence."""

    if not project or "/" in project:
        raise ValueError("project must be a single NDF project identifier")
    if _SHA256_RE.fullmatch(source_sha256) is None:
        raise ValueError("source_sha256 must be a lowercase 64-character hex digest")
    if not receipts:
        raise ValueError("at least one ContractProofReceipt is required")
    for receipt in receipts:
        if not receipt.passed:
            raise ValueError(
                f"cannot export failed or inconclusive receipt: {receipt.subject}"
            )

    clauses = sorted(
        {
            _qualify_clause(project, ob.clause_id)
            for receipt in receipts
            for ob in receipt.obligations
            if ob.clause_id is not None
        }
    )
    if not clauses:
        raise ValueError("at least one obligation must bind an NDF verification clause")

    return {
        "schema": FORMAL_EVIDENCE_SCHEMA,
        "project": project,
        "source_sha256": source_sha256,
        "lean_verified": bool(lean_verified),
        "verified_clauses": clauses,
        "receipts": [receipt.to_dict() for receipt in receipts],
    }


def validate_ndf_formal_evidence(
    payload: Mapping[str, object],
    *,
    project: str,
    known_verification_clauses: set[str],
) -> dict[str, object]:
    """Validate a formal evidence JSON payload against a checked NDF graph."""

    if payload.get("schema") != FORMAL_EVIDENCE_SCHEMA:
        raise ValueError(f"formal evidence requires schema {FORMAL_EVIDENCE_SCHEMA}")
    if payload.get("project") != project:
        raise ValueError("formal evidence project does not match NDF project")
    digest = payload.get("source_sha256")
    if not isinstance(digest, str) or _SHA256_RE.fullmatch(digest) is None:
        raise ValueError("formal evidence requires a canonical 64-hex source_sha256")

    raw_receipts = payload.get("receipts")
    if not isinstance(raw_receipts, list) or not raw_receipts:
        raise ValueError("formal evidence requires a non-empty receipts list")

    obligation_clauses: set[str] = set()
    obligation_count = 0
    for item in raw_receipts:
        if not isinstance(item, dict) or item.get("passed") is not True:
            raise ValueError("formal evidence contains an unpassed contract receipt")
        obligations = item.get("obligations")
        if not isinstance(obligations, list) or not obligations:
            raise ValueError("formal contract receipt has no obligations")
        for ob in obligations:
            if not isinstance(ob, dict):
                raise ValueError("formal obligation entry must be an object")
            if ob.get("status") != "UNSAT" or ob.get("non_vacuous") is not True:
                raise ValueError(
                    "formal evidence rejects non-UNSAT or vacuous obligations"
                )
            obligation_count += 1
            clause = ob.get("clause_id")
            if clause is not None:
                if not isinstance(clause, str) or not clause:
                    raise ValueError("formal obligation clause_id must be a string")
                obligation_clauses.add(_qualify_clause(project, clause))

    declared_clauses = payload.get("verified_clauses")
    if (
        not isinstance(declared_clauses, list)
        or not declared_clauses
        or not all(isinstance(c, str) for c in declared_clauses)
    ):
        raise ValueError("formal evidence requires non-empty verified_clauses")
    normalized_declared = {_qualify_clause(project, c) for c in declared_clauses}
    if normalized_declared != obligation_clauses:
        raise ValueError("verified_clauses does not match obligation clause bindings")
    unknown = sorted(normalized_declared - known_verification_clauses)
    if unknown:
        raise ValueError(
            f"formal evidence references unknown NDF verification clauses: {unknown}"
        )

    unverified = sorted(known_verification_clauses - normalized_declared)
    complete = len(unverified) == 0
    return {
        "schema": FORMAL_EVIDENCE_SCHEMA,
        "source_sha256": digest,
        "lean_verified": bool(payload.get("lean_verified", False)),
        "receipt_count": len(raw_receipts),
        "obligation_count": obligation_count,
        "verified_clauses": sorted(normalized_declared),
        "unverified_clauses": unverified,
        "coverage_status": (
            "COMPLETE_VERIFICATION_CLAUSE_COVERAGE"
            if complete
            else "PARTIAL_VERIFICATION_CLAUSE_COVERAGE"
        ),
        "semantic_status": (
            "FORMAL_CONTRACTS_VERIFIED" if complete else "FORMAL_CONTRACTS_PARTIAL"
        ),
    }
