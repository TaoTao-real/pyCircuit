"""NDF verification-clause formal evidence export and fail-closed validation."""

from __future__ import annotations

import re
from collections.abc import Mapping, Sequence

from .contracts import ContractObligation, ContractProofReceipt
from .stateful_rewrites import REWRITE_AUDIT_SCHEMA, StatefulRewriteSessionResult

FORMAL_EVIDENCE_SCHEMA = "pycircuit-formal-evidence-v1"
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


def _qualify_clause(project: str, clause_id: str) -> str:
    if clause_id.startswith("ndf://"):
        return clause_id
    return f"ndf://{project}/{clause_id}"


def rewrite_session_to_contract_receipt(
    session: StatefulRewriteSessionResult,
    *,
    clause_id: str | None = None,
) -> ContractProofReceipt:
    """Project a verified stateful-rewrite session into an NDF ``ContractProofReceipt``."""

    applied_entries = [e for e in session.entries if e.applied]
    if not applied_entries:
        raise ValueError(
            f"rewrite session for {session.subject!r} has no verified applied rewrites"
        )
    obs: list[ContractObligation] = []
    for entry in applied_entries:
        if entry.obligations:
            for rob in entry.obligations:
                if rob.status != "PROVED":
                    raise ValueError(
                        f"cannot export unproved obligation {rob.name!r} in {entry.rule_id}"
                    )
                obs.append(
                    ContractObligation(
                        name=f"{entry.rule_id}:{entry.target_region}:{rob.name}",
                        status="UNSAT",
                        non_vacuous=True,
                        elapsed_ms=rob.elapsed_ms,
                        clause_id=clause_id,
                    )
                )
        else:
            # Cached receipt.lock replay: record deterministic cache-hit proof obligation.
            obs.append(
                ContractObligation(
                    name=f"{entry.rule_id}:{entry.target_region}:receipt_lock_verified",
                    status="UNSAT",
                    non_vacuous=True,
                    elapsed_ms=entry.elapsed_ms,
                    clause_id=clause_id,
                )
            )
    return ContractProofReceipt(
        contract_kind="guarded_stateful_rewrite",
        subject=session.subject,
        parameters={
            "applied_count": session.applied_count,
            "rejected_count": session.rejected_count,
            "rule_pack_sha256": session.rule_pack_sha256,
            "initial_subgraph_digest": session.initial_graph.subgraph_digest,
            "final_subgraph_digest": session.final_graph.subgraph_digest,
        },
        obligations=tuple(obs),
    )


def build_ndf_formal_evidence(
    receipts: Sequence[ContractProofReceipt],
    *,
    project: str,
    source_sha256: str,
    lean_verified: bool = False,
    stateful_rewrites: Sequence[StatefulRewriteSessionResult] = (),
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

    out: dict[str, object] = {
        "schema": FORMAL_EVIDENCE_SCHEMA,
        "project": project,
        "source_sha256": source_sha256,
        "lean_verified": bool(lean_verified),
        "verified_clauses": clauses,
        "receipts": [receipt.to_dict() for receipt in receipts],
    }
    if stateful_rewrites:
        out["stateful_rewrites"] = [s.to_audit_dict() for s in stateful_rewrites]
    return out


def validate_ndf_formal_evidence(
    payload: Mapping[str, object],
    *,
    project: str,
    known_verification_clauses: set[str],
    contract_policies: Mapping[str, str] | None = None,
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

    raw_rewrites = payload.get("stateful_rewrites", [])
    if not isinstance(raw_rewrites, list):
        raise ValueError("formal evidence stateful_rewrites must be a list")
    applied_rewrite_total = 0
    policies = dict(contract_policies or {})
    for rw in raw_rewrites:
        if not isinstance(rw, dict) or rw.get("schema") != REWRITE_AUDIT_SCHEMA:
            raise ValueError(
                f"stateful_rewrites entry requires schema {REWRITE_AUDIT_SCHEMA}"
            )
        subject = str(rw.get("subject", ""))
        entries = rw.get("entries", [])
        if not isinstance(entries, list):
            raise ValueError("stateful_rewrites entries must be a list")
        for ent in entries:
            if not isinstance(ent, dict):
                raise ValueError("stateful rewrite audit entry must be an object")
            if ent.get("applied") is True:
                if ent.get("status") not in ("VERIFIED_APPLIED", "VERIFIED_CACHED"):
                    raise ValueError(
                        "applied stateful rewrite entry lacks VERIFIED status"
                    )
                if policies.get(subject) == "forbid":
                    raise ValueError(
                        f"formal evidence records applied stateful rewrite on "
                        f"rewrite_policy='forbid' target {subject!r}"
                    )
                for rob in ent.get("obligations", []):
                    if not isinstance(rob, dict) or rob.get("status") != "PROVED":
                        raise ValueError(
                            "applied stateful rewrite contains unproved obligation"
                        )
                applied_rewrite_total += 1

    unverified = sorted(known_verification_clauses - normalized_declared)
    complete = len(unverified) == 0
    return {
        "schema": FORMAL_EVIDENCE_SCHEMA,
        "source_sha256": digest,
        "lean_verified": bool(payload.get("lean_verified", False)),
        "receipt_count": len(raw_receipts),
        "obligation_count": obligation_count,
        "applied_stateful_rewrites": applied_rewrite_total,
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
