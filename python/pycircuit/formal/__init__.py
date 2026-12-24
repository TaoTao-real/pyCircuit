"""Parameterized formal contract primitives, Lean 4 certificates, and NDF evidence."""

from __future__ import annotations

from .contracts import (
    AcyclicChannelLyapunovContract,
    ContractObligation,
    ContractProofReceipt,
    LinearTokenPoolContract,
    RingTableContract,
    ThermometerQueueContract,
    export_run_stimulus,
)
from .graph_loader import (
    GfirStepGraph,
    Z3StepEncoding,
    extract_module_step_graph,
    load_gfir_step_graph,
    verify_step_graph_contracts,
)
from .lean_kernel import render_lean4_certificate, verify_lean4_certificate
from .ndf_evidence import (
    FORMAL_EVIDENCE_SCHEMA,
    build_ndf_formal_evidence,
    rewrite_session_to_contract_receipt,
    validate_ndf_formal_evidence,
)
from .stateful_rewrites import (
    RECEIPT_LOCK_SCHEMA,
    REWRITE_AUDIT_SCHEMA,
    RULE_PACK_SCHEMA,
    ReceiptLockStore,
    RewriteObligationResult,
    RulePackManifest,
    StatefulRewriteAuditEntry,
    StatefulRewriteSessionResult,
    apply_verified_stateful_rewrites,
    load_rule_pack,
)
from .sv_gate import (
    SV_GATE_SCHEMA,
    SvGateTools,
    audit_yosys_gate_synthesis,
    compile_and_emit_sv_pair,
    discover_sv_gate_tools,
    prove_sv_fault_injection_rejected,
    prove_yosys_smt2_inductive_refinement,
    run_full_sv_verification_suite,
    run_iverilog_four_state_lockstep,
    verify_builtin_fifo_sv,
)
from .thermometer import verify_issue_queue_thermometer

__all__ = [
    "AcyclicChannelLyapunovContract",
    "ContractObligation",
    "ContractProofReceipt",
    "FORMAL_EVIDENCE_SCHEMA",
    "GfirStepGraph",
    "LinearTokenPoolContract",
    "RECEIPT_LOCK_SCHEMA",
    "REWRITE_AUDIT_SCHEMA",
    "RULE_PACK_SCHEMA",
    "SV_GATE_SCHEMA",
    "ReceiptLockStore",
    "RewriteObligationResult",
    "RingTableContract",
    "RulePackManifest",
    "StatefulRewriteAuditEntry",
    "StatefulRewriteSessionResult",
    "SvGateTools",
    "ThermometerQueueContract",
    "Z3StepEncoding",
    "apply_verified_stateful_rewrites",
    "audit_yosys_gate_synthesis",
    "build_ndf_formal_evidence",
    "compile_and_emit_sv_pair",
    "discover_sv_gate_tools",
    "export_run_stimulus",
    "extract_module_step_graph",
    "load_gfir_step_graph",
    "load_rule_pack",
    "prove_sv_fault_injection_rejected",
    "prove_yosys_smt2_inductive_refinement",
    "render_lean4_certificate",
    "rewrite_session_to_contract_receipt",
    "run_full_sv_verification_suite",
    "run_iverilog_four_state_lockstep",
    "validate_ndf_formal_evidence",
    "verify_builtin_fifo_sv",
    "verify_issue_queue_thermometer",
    "verify_lean4_certificate",
    "verify_step_graph_contracts",
]
