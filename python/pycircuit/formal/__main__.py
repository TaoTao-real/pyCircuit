"""Standalone CLI for ``pycircuit.formal`` stateful rewrite audit and 4-act demo."""

from __future__ import annotations

import argparse
import hashlib
import json
import stat
import sys
import tempfile
import time
from pathlib import Path

from .._spec import check_spec
from .graph_loader import extract_module_step_graph
from .ndf_evidence import (
    build_ndf_formal_evidence,
    rewrite_session_to_contract_receipt,
)
from .stateful_rewrites import (
    OptimizationGoal,
    apply_verified_stateful_rewrites,
    load_rule_pack,
)


def _render_shift_fifo_source(
    depth: int,
    width: int,
    *,
    contract_literal: str = "",
    unmasked_table_bug: bool = False,
) -> str:
    if unmasked_table_bug:
        return (
            "import pycircuit as ac\n\n"
            "@ac.module\n"
            "def LeakySegmentTable(\n"
            "    begin: ac.u1,\n"
            "    we: ac.u1,\n"
            "    src: ac.u3,\n"
            "    seg_in: ac.u16,\n"
            ") -> ac.u16:\n"
            "    seen: ac.bits[8] = 0\n"
            "    tbl: ac.table[8, ac.u16] = 0\n"
            "    # BUG: reads tbl[src] when bit 0 is set instead of bit `src`!\n"
            "    wrong_first = (seen & 1) == 0\n"
            "    expected = 0 if wrong_first else tbl[src]\n\n"
            "    @ac.rule\n"
            "    def step() -> None:\n"
            "        if begin:\n"
            "            seen = 0\n"
            "        elif we:\n"
            "            one: ac.bits[8] = 1\n"
            "            seen = seen | (one << src)\n"
            "            tbl[src] = seg_in\n\n"
            "    return expected\n"
        )

    cnt_w = max(2, depth.bit_length())
    decorator = f"@ac.module({contract_literal})" if contract_literal else "@ac.module"
    lines = [
        "import pycircuit as ac",
        "",
        "@ac.struct",
        "class FifoOut:",
        "    in_ready: ac.u1",
        "    out_valid: ac.u1",
        f"    out_data: ac.bits[{width}]",
        "",
        decorator,
        "def ShiftFifo(",
        "    clear: ac.u1,",
        "    in_valid: ac.u1,",
        f"    in_data: ac.bits[{width}],",
        "    out_ready: ac.u1,",
        ") -> FifoOut:",
    ]
    for i in range(depth):
        lines.append(f"    s{i}: ac.bits[{width}] = 0")
    lines.append(f"    count: ac.bits[{cnt_w}] = 0")
    lines.extend(
        [
            "",
            "    @ac.rule",
            "    def transact() -> FifoOut:",
            "        out_valid = count != 0",
            "        pop = out_valid & out_ready",
            f"        in_ready = (count < {depth}) | pop",
            "        push = in_valid & in_ready",
            "        res = FifoOut(",
            "            in_ready=in_ready,",
            "            out_valid=out_valid,",
            "            out_data=s0 if out_valid else 0,",
            "        )",
            "        if clear:",
        ]
    )
    for i in range(depth):
        lines.append(f"            s{i} = 0")
    lines.append("            count = 0")
    lines.append("        else:")
    for i in range(depth):
        nxt_slot = f"s{i + 1}" if i + 1 < depth else "0"
        lines.append(f"            after_pop_{i} = {nxt_slot} if pop else s{i}")
    lines.append("            ins_idx = (count - 1) if pop else count")
    for i in range(depth):
        lines.append(
            f"            s{i} = in_data if (push & (ins_idx == {i})) else after_pop_{i}"
        )
    lines.extend(
        [
            "            if push & ~pop:",
            "                count = count + 1",
            "            elif ~push & pop:",
            "                count = count - 1",
            "        return res",
            "",
            "    return transact",
            "",
        ]
    )
    return "\n".join(lines)


def _write_mock_ndf_cli(path: Path) -> Path:
    script = (
        "#!/usr/bin/env python3\n"
        "import json\n"
        "import sys\n"
        "args = sys.argv[1:]\n"
        "if args == ['--machine-version']:\n"
        "    sys.stdout.write(json.dumps({'name': 'ndf', 'format_version': '0.2'}) + '\\n')\n"
        "    raise SystemExit(0)\n"
        "cmd = args[0]\n"
        "if cmd == 'export':\n"
        "    out = args[args.index('--output') + 1]\n"
        "    graph = {\n"
        "        'nodes': [\n"
        "            {'id': 'ndf://fifodemo/REQ-L1-001', 'kind': 'requirement', 'refinement': 'L1', 'modality': 'must', 'status': 'active', 'source': {'path': 'spec.md'}},\n"
        "            {'id': 'ndf://fifodemo/REQ-L2-001', 'kind': 'requirement', 'refinement': 'L2', 'modality': 'must', 'status': 'draft', 'source': {'path': 'spec.md'}},\n"
        "            {'id': 'ndf://fifodemo/OPT-RING-001', 'kind': 'option', 'refinement': 'L2', 'status': 'draft', 'source': {'path': 'spec.md'}},\n"
        "            {'id': 'ndf://fifodemo/VER-001', 'kind': 'verification', 'refinement': 'L3', 'status': 'draft', 'source': {'path': 'spec.md'}}\n"
        "        ],\n"
        "        'edges': [\n"
        "            {'type': 'refines', 'source': 'ndf://fifodemo/REQ-L2-001', 'target': 'ndf://fifodemo/REQ-L1-001'},\n"
        "            {'type': 'verifies', 'source': 'ndf://fifodemo/VER-001', 'target': 'ndf://fifodemo/REQ-L2-001'}\n"
        "        ]\n"
        "    }\n"
        "    open(out, 'w', encoding='utf-8').write(json.dumps(graph))\n"
        "    sys.stdout.write(json.dumps({'schema_version': '0.1', 'ok': True, 'data': {}}) + '\\n')\n"
        "elif cmd == 'report':\n"
        "    sys.stdout.write(json.dumps({'schema_version': '0.1', 'ok': True, 'data': {'unverified': []}}) + '\\n')\n"
        "elif cmd == 'query':\n"
        "    sys.stdout.write(json.dumps({'schema_version': '0.1', 'ok': True, 'data': [{'id': 'ndf://fifodemo/REQ-L1-001', 'status': 'active'}]}) + '\\n')\n"
        "else:\n"
        "    sys.stdout.write(json.dumps({'schema_version': '0.1', 'ok': True, 'data': {'status': 'clean'}}) + '\\n')\n"
    )
    path.write_text(script, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return path


def run_four_act_demo(repo_root: Path | None = None) -> dict[str, object]:
    """Execute the 4-Act Verified Stateful Rewrite Flagship Demo (< 15s, 0 LLM, 0 Lean runtime)."""

    t0 = time.perf_counter()
    auto_root = Path(__file__).resolve().parents[3]
    root = repo_root if repo_root is not None else auto_root
    manifest = load_rule_pack()

    with tempfile.TemporaryDirectory(prefix="pyc_stateful_demo_") as tmp_dir:
        tmp = Path(tmp_dir)
        lock_file = tmp / "receipt.lock"

        # ------------------------------------------------------------------
        # Act 1: Real WSE-Lite Receive (R4) + ShiftFifo(16, 32) (R2) + Cache Hit
        # ------------------------------------------------------------------
        wse_rx = root / "designs" / "wse" / "wse-lite" / "model" / "rx.py"
        if not wse_rx.is_file():
            raise FileNotFoundError(f"expected WSE-Lite rx.py at {wse_rx}")
        rx_graph = extract_module_step_graph(
            wse_rx, source_root=wse_rx.parent, four_state=True
        )
        rx_session = apply_verified_stateful_rewrites(
            rx_graph,
            subject="WseLiteReceive",
            receipt_lock_path=lock_file,
        )

        fifo16_file = tmp / "shift_fifo_16x32.py"
        fifo16_file.write_text(_render_shift_fifo_source(16, 32), encoding="utf-8")
        fifo16_graph = extract_module_step_graph(fifo16_file, four_state=True)
        fifo16_cold = apply_verified_stateful_rewrites(
            fifo16_graph,
            subject="ShiftFifo16x32",
            optimization_goal="fmax",
            receipt_lock_path=lock_file,
        )
        fifo16_warm = apply_verified_stateful_rewrites(
            fifo16_graph,
            subject="ShiftFifo16x32",
            optimization_goal="fmax",
            receipt_lock_path=lock_file,
        )

        # ------------------------------------------------------------------
        # Act 2: Fail-Closed Rejection of Illegal / Buggy Designs
        # ------------------------------------------------------------------
        iq_path = root / "examples" / "issue_queue_2picker" / "issue_queue_2picker.py"
        iq_graph = extract_module_step_graph(iq_path, four_state=True)
        iq_session = apply_verified_stateful_rewrites(
            iq_graph,
            subject="IssueQueue2Picker",
            ignore_cost_model=True,
        )

        leaky_file = tmp / "leaky_table.py"
        leaky_file.write_text(
            _render_shift_fifo_source(8, 16, unmasked_table_bug=True),
            encoding="utf-8",
        )
        leaky_graph = extract_module_step_graph(leaky_file, four_state=True)
        leaky_session = apply_verified_stateful_rewrites(
            leaky_graph,
            subject="LeakySegmentTable",
        )

        corrupted_ring_session = apply_verified_stateful_rewrites(
            fifo16_graph,
            subject="CorruptedRingWitness",
            _inject_r2_wrap_bug=True,
        )

        # ------------------------------------------------------------------
        # Act 3: Frontend contract={...} & NDF 0.2 spec-check Gate
        # ------------------------------------------------------------------
        ndf_bin = _write_mock_ndf_cli(tmp / "fake_ndf")
        proj_lockstep = tmp / "proj_lockstep"
        proj_lockstep.mkdir()
        (proj_lockstep / "spec.md").write_text("# Demo Spec\n", encoding="utf-8")
        lockstep_src = _render_shift_fifo_source(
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
            "\n# ndf: verifies=VER-001\n"
            "def verify_fifo_refinement() -> None:\n"
            "    pass\n"
        )
        (proj_lockstep / "fifo.py").write_text(lockstep_src, encoding="utf-8")
        g_lockstep = extract_module_step_graph(
            proj_lockstep / "fifo.py", module_name="ShiftFifo", four_state=True
        )
        s_lockstep = apply_verified_stateful_rewrites(g_lockstep, subject="ShiftFifo")
        ev_lockstep = build_ndf_formal_evidence(
            [rewrite_session_to_contract_receipt(s_lockstep, clause_id="VER-001")],
            project="fifodemo",
            source_sha256=hashlib.sha256(lockstep_src.encode("utf-8")).hexdigest(),
            lean_verified=True,
            stateful_rewrites=[s_lockstep],
        )
        ev_file = tmp / "formal-evidence.json"
        ev_file.write_text(json.dumps(ev_lockstep, indent=2) + "\n", encoding="utf-8")
        spec_report = check_spec(
            str(proj_lockstep),
            str(ndf_bin),
            str(tmp / "spec_out_lockstep"),
            formal_evidence=str(ev_file),
        )

        # Now verify rewrite_policy='forbid' blocks rewrites AND fails spec-check on tampered evidence!
        proj_forbid = tmp / "proj_forbid"
        proj_forbid.mkdir()
        (proj_forbid / "spec.md").write_text("# Demo Spec\n", encoding="utf-8")
        forbid_src = lockstep_src.replace("'lockstep'", "'forbid'")
        (proj_forbid / "fifo.py").write_text(forbid_src, encoding="utf-8")
        g_forbid = extract_module_step_graph(
            proj_forbid / "fifo.py", module_name="ShiftFifo", four_state=True
        )
        s_forbid = apply_verified_stateful_rewrites(g_forbid, subject="ShiftFifo")
        forbid_tamper_rejected = False
        try:
            check_spec(
                str(proj_forbid),
                str(ndf_bin),
                str(tmp / "spec_out_forbid"),
                formal_evidence=str(ev_file),
            )
        except ValueError:
            forbid_tamper_rejected = True

        # ------------------------------------------------------------------
        # Act 4: Cost-Model 7nm Cutoff & Rule Pack Summary
        # ------------------------------------------------------------------
        fifo8_file = tmp / "shift_fifo_8x32.py"
        fifo8_file.write_text(_render_shift_fifo_source(8, 32), encoding="utf-8")
        fifo8_graph = extract_module_step_graph(fifo8_file, four_state=True)
        fifo8_fmax_gate = apply_verified_stateful_rewrites(
            fifo8_graph,
            subject="ShiftFifo8x32FmaxGate",
            optimization_goal="fmax",
        )

        total_ms = (time.perf_counter() - t0) * 1000.0
        summary: dict[str, object] = {
            "demo": "pycircuit-verified-stateful-rewrites-4act-v1",
            "total_elapsed_ms": round(total_ms, 3),
            "llm_calls": 0,
            "lean_runtime_invocations": 0,
            "rule_pack_sha256": manifest.sha256,
            "act1_verified_reuse_and_cache": {
                "wse_lite_rx_r4_status": rx_session.entries[0].status,
                "wse_lite_rx_r4_elapsed_ms": round(rx_session.entries[0].elapsed_ms, 3),
                "wse_lite_rx_table_new_init": rx_session.final_graph.tables[
                    "next_segment"
                ]["init_bits"],
                "shift_fifo_16x32_r2_cold_status": fifo16_cold.entries[0].status,
                "shift_fifo_16x32_r2_cold_elapsed_ms": round(
                    fifo16_cold.entries[0].elapsed_ms, 3
                ),
                "shift_fifo_16x32_r2_warm_status": fifo16_warm.entries[0].status,
                "shift_fifo_16x32_r2_warm_elapsed_ms": round(
                    fifo16_warm.entries[0].elapsed_ms, 3
                ),
            },
            "act2_fail_closed_rejections": {
                "issue_queue_2picker": {
                    "status": iq_session.entries[0].status,
                    "reason_code": iq_session.entries[0].reason_code,
                    "offending_line": (
                        iq_session.entries[0].offending_span.line
                        if iq_session.entries[0].offending_span is not None
                        else None
                    ),
                },
                "leaky_four_state_x_table": {
                    "status": leaky_session.entries[0].status,
                    "reason_code": leaky_session.entries[0].reason_code,
                },
                "corrupted_ring_pointer_wrap": {
                    "status": corrupted_ring_session.entries[0].status,
                    "reason_code": corrupted_ring_session.entries[0].reason_code,
                },
            },
            "act3_contract_and_ndf_spec_check": {
                "lockstep_spec_check_status": spec_report["status"],
                "lockstep_semantic_validation": spec_report["semantic_validation"],
                "forbid_rewrite_status": s_forbid.entries[0].status,
                "forbid_reason_code": s_forbid.entries[0].reason_code,
                "forbid_tampered_evidence_rejected": forbid_tamper_rejected,
            },
            "act4_silicon_7nm_calibration": {
                "fifo_8x32_fmax_goal_status": fifo8_fmax_gate.entries[0].status,
                "fifo_8x32_fmax_goal_reason": fifo8_fmax_gate.entries[0].reason_code,
                "rules": {
                    rid: rspec["cost_model"] for rid, rspec in manifest.rules.items()
                },
            },
        }
        return summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python3 -m pycircuit.formal",
        description="Verified stateful GFIR rewrite engine and 4-Act flagship demo",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    audit_p = sub.add_parser(
        "rewrite-audit",
        help="Run guarded stateful rewrite matching, 4-state Z3 checking, and receipt caching",
    )
    audit_p.add_argument(
        "--source", required=True, help="Path to @ac.module Python file"
    )
    audit_p.add_argument("--module", help="Optional @ac.module function name")
    audit_p.add_argument("--source-root", help="Optional capture confinement root")
    audit_p.add_argument(
        "--goal",
        choices=("balanced", "fmax"),
        default="balanced",
        help="ASAP7 7nm cost-model optimization goal",
    )
    audit_p.add_argument("--receipt-lock", help="Optional path to receipt.lock cache")
    audit_p.add_argument("--output", help="Optional path to write rewrite_audit.json")

    demo_p = sub.add_parser(
        "demo",
        help="Run the 4-Act Verified Stateful Rewrite Flagship Demo",
    )
    demo_p.add_argument(
        "--repo-root", help="Optional pyCircuit repository checkout root"
    )
    demo_p.add_argument("--output", help="Optional path to write demo JSON summary")

    sv_p = sub.add_parser(
        "verify-sv",
        help="Run the independent post-emission SystemVerilog formal & 4-state verification gate",
    )
    sv_p.add_argument("--repo-root", help="Optional pyCircuit repository checkout root")
    sv_p.add_argument(
        "--cycles",
        type=int,
        default=600,
        help="Number of 4-state Icarus Verilog lockstep cycles per design (default: 600)",
    )
    sv_p.add_argument("--output", help="Optional path to write SV gate JSON receipt")

    args = parser.parse_args(argv)
    if args.cmd == "verify-sv":
        from .sv_gate import run_full_sv_verification_suite

        repo_root = (
            Path(args.repo_root).resolve(strict=True) if args.repo_root else None
        )
        sv_report = run_full_sv_verification_suite(
            repo_root=repo_root, sim_cycles=args.cycles
        )
        rendered = json.dumps(sv_report, indent=2) + "\n"
        if args.output:
            out_p = Path(args.output)
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_text(rendered, encoding="utf-8")
        sys.stdout.write(rendered)
        return 0 if sv_report["overall_pass"] else 1
    if args.cmd == "rewrite-audit":
        graph = extract_module_step_graph(
            args.source,
            module_name=args.module,
            source_root=args.source_root,
            four_state=True,
        )
        goal: OptimizationGoal = "fmax" if args.goal == "fmax" else "balanced"
        session = apply_verified_stateful_rewrites(
            graph,
            subject=args.module or Path(args.source).stem,
            optimization_goal=goal,
            receipt_lock_path=args.receipt_lock,
        )
        rendered = json.dumps(session.to_audit_dict(), indent=2) + "\n"
        if args.output:
            out_p = Path(args.output)
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_text(rendered, encoding="utf-8")
        else:
            sys.stdout.write(rendered)
        return 0

    repo_root = Path(args.repo_root).resolve(strict=True) if args.repo_root else None
    report = run_four_act_demo(repo_root=repo_root)
    rendered = json.dumps(report, indent=2) + "\n"
    if args.output:
        out_p = Path(args.output)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(rendered, encoding="utf-8")
    sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
