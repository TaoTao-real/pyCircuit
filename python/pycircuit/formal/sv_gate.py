"""Independent post-emission SystemVerilog verification gate (Yosys + Z3 + Icarus).

Closes the ``GFIR -> HWIR -> SystemVerilog`` trusted-computing-base (TCB) gap by
verifying emitted physical SystemVerilog directly with third-party EDA/SMT tools:

1. **Yosys Gate-Level Synthesis Audit**: synthesizes ``before`` and ``after``
   physical SV bundles (``-DSYNTHESIS``) to standard gate/FF primitives and
   measures exact synchronous-reset flip-flop elimination (``$_SDFF* -> $_DFF*``).
2. **Independent Yosys ``write_smt2`` + Z3 Unbounded Inductive Proof**: exports
   independent Yosys RTLIL transition systems directly from emitted ``.sv``/``.v``
   files and proves 1-step inductive refinement from arbitrary ASIC power-on
   flip-flop states after 1 synchronous reset pulse AND across arbitrary mid-run
   synchronous resets (plus SV-level fault-injection falsification).
3. **Built-in ``include/verilog/fifo.v`` Formal Refinement**: proves ``pyCircuit``'s
   native ``ac.queue`` ring-buffer primitive equivalent to a canonical shift-queue
   reference across ``READY_POLICY`` in ``{0, 1}`` and power-of-2 / non-power-of-2 depths.
4. **Icarus Verilog 4-State (``'x``-Initialized + Mid-Run ``pyc_rst``) Lockstep**:
   co-simulates unmodified ``before`` and ``after`` physical SV bundles with
   ``===`` case equality and ``'x`` leak checking.
"""

from __future__ import annotations

import ast
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path

from .. import packaged_toolchain
from .._driver import compile_command, link_command
from .._emit import emit_command
from .contracts import _load_z3

SV_GATE_SCHEMA = "pycircuit-sv-formal-gate-v1"


@dataclass(frozen=True)
class SvGateTools:
    """Resolved external EDA binaries and runtime Verilog primitive directory."""

    yosys: Path
    iverilog: Path
    vvp: Path
    verilog_include_dir: Path


def _find_tool(
    env_var: str, binary_name: str, fallback_paths: Sequence[str]
) -> Path | None:
    override = os.environ.get(env_var)
    if override:
        p = Path(override)
        return p if p.is_file() else None
    found = shutil.which(binary_name)
    if found:
        return Path(found)
    for raw in fallback_paths:
        cand = Path(raw)
        if cand.is_file():
            return cand
    return None


def discover_sv_gate_tools(repo_root: Path | None = None) -> SvGateTools | None:
    """Locate Yosys, Icarus Verilog (iverilog + vvp), and ``include/verilog``."""

    yosys = _find_tool("YOSYS", "yosys", ("/opt/eda/yosys/0.69/bin/yosys",))
    iverilog = _find_tool(
        "IVERILOG", "iverilog", ("/opt/eda/iverilog/13.0/bin/iverilog",)
    )
    vvp = _find_tool("VVP", "vvp", ("/opt/eda/iverilog/13.0/bin/vvp",))
    if yosys is None or iverilog is None or vvp is None:
        return None

    inc_override = os.environ.get("PYCIRCUIT_RUNTIME_INCLUDE_DIR")
    candidates: list[Path] = []
    if inc_override:
        candidates.append(Path(inc_override) / "verilog")
    for root in (
        packaged_toolchain._installed_prefix_root(),
        packaged_toolchain.bundled_toolchain_root(),
    ):
        if root is not None:
            candidates.append(root / "include" / "verilog")
    auto_root = (
        repo_root if repo_root is not None else Path(__file__).resolve().parents[3]
    )
    candidates.append(auto_root / "include" / "verilog")

    verilog_inc = next((c for c in candidates if (c / "dffe.v").is_file()), None)
    if verilog_inc is None:
        return None
    return SvGateTools(
        yosys=yosys,
        iverilog=iverilog,
        vvp=vvp,
        verilog_include_dir=verilog_inc,
    )


def _safe_eval_int_expr(expr: str) -> int:
    node = ast.parse(expr.strip(), mode="eval")

    def eval_node(n: ast.AST) -> int:
        if isinstance(n, ast.Expression):
            return eval_node(n.body)
        if isinstance(n, ast.Constant) and isinstance(n.value, int):
            return int(n.value)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.UAdd, ast.USub)):
            v = eval_node(n.operand)
            return v if isinstance(n.op, ast.UAdd) else -v
        if isinstance(n, ast.BinOp) and isinstance(
            n.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv)
        ):
            lhs = eval_node(n.left)
            rhs = eval_node(n.right)
            if isinstance(n.op, ast.Add):
                return lhs + rhs
            if isinstance(n.op, ast.Sub):
                return lhs - rhs
            if isinstance(n.op, ast.Mult):
                return lhs * rhs
            return lhs // rhs
        raise ValueError(f"unsupported SV width expression: {expr!r}")

    return eval_node(node)


def _adapt_primitive_for_yosys(text: str) -> str:
    text = text.replace(
        "parameter type T = logic [0:0],",
        "parameter int unsigned PYC_T_BITS = 1,",
    )
    text = text.replace(
        "parameter T pyc_initial = 'x,",
        "parameter logic [PYC_T_BITS-1:0] pyc_initial = {PYC_T_BITS{1'bx}},",
    )
    text = re.sub(r"\binput\s+tri1\b", "input wire", text)
    text = re.sub(r"\binput\s+wire\s+T\b", "input wire [PYC_T_BITS-1:0]", text)
    text = re.sub(r"\boutput\s+wire\s+T\b", "output wire [PYC_T_BITS-1:0]", text)
    text = re.sub(r"\binput\s+T\b", "input logic [PYC_T_BITS-1:0]", text)
    text = re.sub(
        r"\bfunction\s+automatic\s+T\b",
        "function automatic logic [PYC_T_BITS-1:0]",
        text,
    )
    text = text.replace(
        "localparam int unsigned PAYLOAD_BITS = $bits(T);",
        "localparam int unsigned PAYLOAD_BITS = PYC_T_BITS;\n"
        "    typedef logic [PYC_T_BITS-1:0] T;",
    )

    def fix_fn_return(match: re.Match[str]) -> str:
        fn_name = match.group(1)
        return match.group(0).replace("return result;", f"{fn_name} = result;")

    return re.sub(
        r"function\s+automatic\s+\S+\s+(\w+)\s*\(.*?endfunction",
        fix_fn_return,
        text,
        flags=re.S,
    )


def _prepare_yosys_bundle(
    sv_dir: Path,
    out_dir: Path,
    verilog_include_dir: Path,
) -> tuple[list[Path], str]:
    """Monomorphize ``parameter type T`` bindings for Yosys ``read_verilog -sv``."""

    out_dir.mkdir(parents=True, exist_ok=True)
    generated = json.loads((sv_dir / "generated.json").read_text(encoding="utf-8"))
    rtl_entries = [
        (row["path"], (sv_dir / row["path"]).read_text(encoding="utf-8"))
        for row in generated["files"]
        if row["role"] == "rtl"
    ]

    type_widths: dict[str, int] = {}
    for _rel, text in rtl_entries:
        for m in re.finditer(
            r"typedef\s+struct\s+packed\s*\{([^}]*)\}\s*(\w+)\s*;",
            text,
            re.S,
        ):
            body, name = m.group(1), m.group(2)
            total_w = 0
            for raw_line in body.splitlines():
                line = raw_line.strip().rstrip(";").strip()
                if not line:
                    continue
                lm = re.match(r"logic\s*\[\((.+)\)-1:0\]\s+\w+$", line)
                if lm:
                    total_w += _safe_eval_int_expr(lm.group(1))
                    continue
                lm2 = re.match(r"logic\s*\[(\d+):0\]\s+\w+$", line)
                if lm2:
                    total_w += int(lm2.group(1)) + 1
                    continue
                tm = re.match(r"(?:pycircuit_types::)?(\w+)\s+\w+$", line)
                if tm and tm.group(1) in type_widths:
                    total_w += type_widths[tm.group(1)]
                    continue
                raise ValueError(f"cannot determine width of struct field: {line!r}")
            type_widths[name] = total_w
            type_widths[f"pycircuit_types::{name}"] = total_w

    def resolve_t_width(type_expr: str) -> int:
        expr = type_expr.strip()
        if expr in type_widths:
            return type_widths[expr]
        lm = re.match(r"logic\s*\[\((.+)\)-1:0\]$", expr)
        if lm:
            return _safe_eval_int_expr(lm.group(1))
        lm2 = re.match(r"logic\s*\[(\d+):0\]$", expr)
        if lm2:
            return int(lm2.group(1)) + 1
        raise ValueError(f"unsupported .T(...) type parameter: {expr!r}")

    staged_files: list[Path] = []
    for prim_name in ("dff", "dffe", "fifo"):
        src_prim = verilog_include_dir / f"{prim_name}.v"
        dst_prim = out_dir / f"{prim_name}.sv"
        dst_prim.write_text(
            _adapt_primitive_for_yosys(src_prim.read_text(encoding="utf-8")),
            encoding="utf-8",
        )
        staged_files.append(dst_prim)

    for rel, text in rtl_entries:
        chunks: list[str] = []
        cursor = 0
        while True:
            pos = text.find(".T(", cursor)
            if pos < 0:
                chunks.append(text[cursor:])
                break
            chunks.append(text[cursor:pos])
            end = pos + 3
            depth = 1
            while end < len(text) and depth > 0:
                if text[end] == "(":
                    depth += 1
                elif text[end] == ")":
                    depth -= 1
                end += 1
            width = resolve_t_width(text[pos + 3 : end - 1])
            chunks.append(f".PYC_T_BITS({width})")
            cursor = end
        adapted = re.sub(r"\+\+(pyc_\w+)", r"\1 = \1 + 1", "".join(chunks))
        rel_sv = rel[:-2] + ".sv" if rel.endswith(".v") else rel
        dst = out_dir / rel_sv
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(adapted, encoding="utf-8")
        staged_files.append(dst)

    return staged_files, str(generated["root_rtl_name"])


def compile_and_emit_sv_pair(
    sources: Sequence[Path],
    *,
    source_root: Path,
    top: str,
    out_dir: Path,
    optimization_goal: str = "balanced",
) -> dict[str, object]:
    """Compile a Python closure twice (baseline vs ``--stateful-rewrites``) and emit SV + C++."""

    out_dir.mkdir(parents=True, exist_ok=True)
    unit_dirs: list[Path] = []
    for idx, src in enumerate(sources):
        u_dir = out_dir / f"unit_{idx}_{src.stem}"
        compile_command(
            source=src,
            source_root=source_root,
            interface_units=tuple(unit_dirs),
            output=u_dir,
        )
        unit_dirs.append(u_dir)

    before_gfir = out_dir / "before_gfir"
    after_gfir = out_dir / "after_gfir"
    before_ac = out_dir / "before.ac"
    after_ac = out_dir / "after.ac"

    link_command(
        units=unit_dirs,
        top=top,
        target="gfir",
        output=before_gfir,
    )
    link_command(
        units=unit_dirs,
        top=top,
        target="gfir",
        stateful_rewrites=True,
        optimization_goal=optimization_goal,
        output=after_gfir,
    )
    link_command(from_gfir=before_gfir, target="final", output=before_ac)
    link_command(from_gfir=after_gfir, target="final", output=after_ac)

    before_sv = out_dir / "before_sv"
    after_sv = out_dir / "after_sv"
    before_cpp = out_dir / "before_cpp"
    after_cpp = out_dir / "after_cpp"
    emit_command(
        final=before_ac,
        target="verilog",
        rtl_mode="physical",
        output=before_sv,
    )
    emit_command(
        final=after_ac,
        target="verilog",
        rtl_mode="physical",
        output=after_sv,
    )
    emit_command(final=before_ac, target="cpp", output=before_cpp)
    emit_command(final=after_ac, target="cpp", output=after_cpp)

    after_rtl_text = "\n".join(
        (after_sv / row["path"]).read_text(encoding="utf-8")
        for row in json.loads(
            (after_sv / "generated.json").read_text(encoding="utf-8")
        )["files"]
        if row["role"] == "rtl"
    )
    return {
        "before_gfir": before_gfir,
        "after_gfir": after_gfir,
        "before_ac": before_ac,
        "after_ac": after_ac,
        "before_sv": before_sv,
        "after_sv": after_sv,
        "before_cpp": before_cpp,
        "after_cpp": after_cpp,
        "gfir_changed": (before_gfir / "design.gfir.mlir").read_text(encoding="utf-8")
        != (after_gfir / "design.gfir.mlir").read_text(encoding="utf-8"),
        "reset_none_instances": after_rtl_text.count(".pyc_reset_kind(0)"),
        "uninitialized_instances": after_rtl_text.count(".pyc_has_initial(1'b0)"),
    }


def _classify_yosys_cells(cells_by_type: Mapping[str, int]) -> dict[str, int]:
    sync_reset_ffs = 0
    unreset_ffs = 0
    other_ffs = 0
    for cell_type, count in cells_by_type.items():
        up = cell_type.upper()
        if "DFF" not in up:
            continue
        if "SDFF" in up:
            sync_reset_ffs += int(count)
        elif up.startswith(("$_DFF_", "$_DFFE_")):
            unreset_ffs += int(count)
        else:
            other_ffs += int(count)
    return {
        "sync_reset_ffs": sync_reset_ffs,
        "unreset_ffs": unreset_ffs,
        "other_ffs": other_ffs,
        "total_ffs": sync_reset_ffs + unreset_ffs + other_ffs,
    }


def audit_yosys_gate_synthesis(
    before_sv_dir: Path,
    after_sv_dir: Path,
    tools: SvGateTools,
) -> dict[str, object]:
    """Run Yosys gate-level techmap synthesis and compute synchronous-reset FF deltas."""

    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="pyc_yosys_audit_") as tmp_name:
        tmp = Path(tmp_name)
        stats: dict[str, dict[str, object]] = {}
        for label, sv_dir in (("before", before_sv_dir), ("after", after_sv_dir)):
            files, top = _prepare_yosys_bundle(
                sv_dir, tmp / label, tools.verilog_include_dir
            )
            stat_json = tmp / f"{label}_stat.json"
            script = (
                "read_verilog -sv -DSYNTHESIS "
                + " ".join(str(p) for p in files)
                + f"; hierarchy -check -top {top}; proc; flatten; opt; memory; opt; "
                f"techmap; opt; tee -q -o {stat_json} stat -json"
            )
            completed = subprocess.run(
                [str(tools.yosys), "-q", "-p", script],
                text=True,
                capture_output=True,
                check=False,
            )
            if completed.returncode != 0:
                raise RuntimeError(
                    f"Yosys gate synthesis failed ({label}): {completed.stderr.strip()}"
                )
            raw = json.loads(stat_json.read_text(encoding="utf-8"))
            design = raw["design"]
            classified = _classify_yosys_cells(design["num_cells_by_type"])
            stats[label] = {
                "total_cells": int(design["num_cells"]),
                **classified,
            }

    b = stats["before"]
    a = stats["after"]
    return {
        "before": b,
        "after": a,
        "sync_reset_ff_delta": int(a["sync_reset_ffs"]) - int(b["sync_reset_ffs"]),
        "unreset_ff_delta": int(a["unreset_ffs"]) - int(b["unreset_ffs"]),
        "total_cell_delta": int(a["total_cells"]) - int(b["total_cells"]),
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def _parse_yosys_smt2_meta(
    smt_text: str,
) -> tuple[dict[str, int], dict[str, int], dict[str, int]]:
    inputs: dict[str, int] = {}
    outputs: dict[str, int] = {}
    registers: dict[str, int] = {}
    for line in smt_text.splitlines():
        m = re.match(r"; yosys-smt2-(input|output|register)\s+(\S+)\s+(\d+)", line)
        if not m:
            continue
        kind, name, width = m.group(1), m.group(2), int(m.group(3))
        if kind == "input":
            inputs[name] = width
        elif kind == "output":
            outputs[name] = width
        else:
            registers[name] = width
    return inputs, outputs, registers


def _discover_reset_none_tables(after_sv_dir: Path) -> set[str]:
    generated = json.loads(
        (after_sv_dir / "generated.json").read_text(encoding="utf-8")
    )
    unreset_tables: set[str] = set()
    for row in generated["files"]:
        if row["role"] != "rtl":
            continue
        text = (after_sv_dir / row["path"]).read_text(encoding="utf-8")
        for m in re.finditer(
            r"dffe\s*#\(([^;]*?)\)\s*pyc_instance_(\w+)\s*\(",
            text,
            re.S,
        ):
            params, var_name = m.group(1), m.group(2)
            if ".pyc_reset_kind(0)" in params:
                unreset_tables.add(var_name)
    return unreset_tables


def _build_sv_refinement_formula(
    regs_before: Mapping[str, int],
    regs_after: Mapping[str, int],
    unreset_table_names: set[str],
) -> tuple[str, str]:
    """Construct SMT-LIB2 relational invariant ``R(sb, sa)`` from synthesized SV registers."""

    # Detect R2 (ShiftToRingFifo): `after` owns `pyc_instances_ring_mem*[0..N-1]`,
    # `pyc_instance_ring_head*`, and `pyc_instance_ring_tail*`.
    ring_head_reg = next(
        (
            r
            for r in regs_after
            if re.search(r"\.pyc_instance_ring_head(?:_\d+)?\.q_current$", r)
        ),
        None,
    )
    if ring_head_reg is not None:
        prefix = ring_head_reg[: ring_head_reg.index(".pyc_instance_ring_head")]
        head_suffix = ring_head_reg[len(prefix) + 1 :]
        tail_reg = next(
            r
            for r in regs_after
            if r.startswith(prefix + ".pyc_instance_ring_tail")
            and r.endswith(".q_current")
        )
        mem_regs: dict[int, str] = {}
        for r in regs_after:
            m = re.match(
                re.escape(prefix)
                + r"\.pyc_instances_(ring_mem(?:_\d+)?)\[(\d+)\]\.pyc_instance_\1\.q_current$",
                r,
            )
            if m:
                mem_regs[int(m.group(2))] = r
        depth = len(mem_regs)
        if depth < 2:
            raise ValueError("unable to recover ring_mem lanes in Yosys SMT2")

        after_only = {ring_head_reg, tail_reg, *mem_regs.values()}
        shared_regs = sorted(set(regs_before) & (set(regs_after) - after_only))
        slot_only = sorted(set(regs_before) - set(shared_regs))
        if len(slot_only) != depth:
            raise ValueError(
                f"R2 register mismatch: {len(slot_only)} before-only slots vs depth {depth}"
            )

        def slot_index(reg_name: str) -> int:
            m = re.search(r"(\d+)\.q_current$", reg_name)
            if not m:
                raise ValueError(f"cannot parse shift slot ordinal from {reg_name}")
            return int(m.group(1))

        ordered_slots = sorted(slot_only, key=slot_index)
        # Locate count register among shared registers (width >= ceil(log2(depth + 1))).
        count_reg = next(
            r
            for r in shared_regs
            if r.startswith(prefix + ".pyc_instance_") and (1 << regs_after[r]) > depth
        )
        cw = regs_after[count_reg]
        pw = regs_after[ring_head_reg]
        aw = max(cw, pw) + 1

        def ring_lookup(idx_expr: str) -> str:
            acc = f"(|pyc_after_n {mem_regs[0]}| sa)"
            for k in range(1, depth):
                acc = (
                    f"(ite (= {idx_expr} (_ bv{k} {aw})) "
                    f"(|pyc_after_n {mem_regs[k]}| sa) {acc})"
                )
            return acc

        lines = [
            "(define-fun R ((sb |pyc_before_s|) (sa |pyc_after_s|)) Bool",
            f"  (let ((cnt_b ((_ zero_extend {aw - cw}) (|pyc_before_n {count_reg}| sb)))",
            f"        (cnt_a ((_ zero_extend {aw - cw}) (|pyc_after_n {count_reg}| sa)))",
            f"        (hd ((_ zero_extend {aw - pw}) (|pyc_after_n {ring_head_reg}| sa)))",
            f"        (tl ((_ zero_extend {aw - pw}) (|pyc_after_n {tail_reg}| sa))))",
            "  (and",
            f"    (bvule cnt_a (_ bv{depth} {aw}))",
            f"    (bvult hd (_ bv{depth} {aw}))",
            f"    (bvult tl (_ bv{depth} {aw}))",
            f"    (= (ite (bvuge (bvadd hd cnt_a) (_ bv{depth} {aw})) "
            f"(bvsub (bvadd hd cnt_a) (_ bv{depth} {aw})) (bvadd hd cnt_a)) tl)",
        ]
        for reg in shared_regs:
            lines.append(f"    (= (|pyc_before_n {reg}| sb) (|pyc_after_n {reg}| sa))")
            if reg.endswith(".initialized") and regs_after[reg] == 1:
                lines.append(f"    (|pyc_after_n {reg}| sa)")
        for i, slot_reg in enumerate(ordered_slots):
            phys = (
                f"(ite (bvuge (bvadd hd (_ bv{i} {aw})) (_ bv{depth} {aw})) "
                f"(bvsub (bvadd hd (_ bv{i} {aw})) (_ bv{depth} {aw})) "
                f"(bvadd hd (_ bv{i} {aw})))"
            )
            lines.append(
                f"    (=> (bvult (_ bv{i} {aw}) cnt_a) "
                f"(= (|pyc_before_n {slot_reg}| sb) {ring_lookup(phys)}))"
            )
        lines.append("  )))")
        return (
            "\n".join(lines),
            f"R2_ShiftToRingFifo(depth={depth}, head={head_suffix})",
        )

    # Case B: R4 (MaskIsolatedUnresetTable) or pure identity equivalence.
    if set(regs_before) != set(regs_after):
        raise ValueError(
            "unexpected SV register set difference without R2 ring buffer structure"
        )

    table_lanes: dict[tuple[str, str], dict[int, str]] = {}
    for reg in regs_after:
        m = re.match(
            r"^(.*)\.pyc_instances_(\w+)\[(\d+)\]\.pyc_instance_\2\.q_current$",
            reg,
        )
        if m and m.group(2) in unreset_table_names:
            table_lanes.setdefault((m.group(1), m.group(2)), {})[int(m.group(3))] = reg

    lane_to_mask: dict[str, tuple[str, int]] = {}
    summary_tags: list[str] = []
    for (scope, tbl_name), lanes in sorted(table_lanes.items()):
        n_slots = len(lanes)
        mask_candidates = [
            r
            for r, w in regs_after.items()
            if w == n_slots
            and r.startswith(scope + ".pyc_instance_")
            and r.endswith(".q_current")
            and f".pyc_instance_{tbl_name}." not in r
        ]
        if len(mask_candidates) != 1:
            raise ValueError(
                f"expected unique {n_slots}-bit mask register in {scope} for {tbl_name}, "
                f"found {mask_candidates}"
            )
        mask_reg = mask_candidates[0]
        summary_tags.append(f"R4({tbl_name}[{n_slots}] masked by {mask_reg})")
        for idx, lane_reg in lanes.items():
            lane_to_mask[lane_reg] = (mask_reg, idx)

    lines = ["(define-fun R ((sb |pyc_before_s|) (sa |pyc_after_s|)) Bool (and"]
    for reg in sorted(regs_before):
        if reg in lane_to_mask:
            mask_reg, bit_idx = lane_to_mask[reg]
            lines.append(
                f"  (=> (= ((_ extract {bit_idx} {bit_idx}) (|pyc_after_n {mask_reg}| sa)) #b1) "
                f"(= (|pyc_before_n {reg}| sb) (|pyc_after_n {reg}| sa)))"
            )
        else:
            lines.append(f"  (= (|pyc_before_n {reg}| sb) (|pyc_after_n {reg}| sa))")
            if reg.endswith(".initialized") and regs_after[reg] == 1:
                lines.append(f"  (|pyc_after_n {reg}| sa)")
    lines.append("))")
    kind = ", ".join(summary_tags) if summary_tags else "ExactRegisterIdentity"
    return "\n".join(lines), kind


def prove_yosys_smt2_inductive_refinement(
    before_sv_dir: Path,
    after_sv_dir: Path,
    tools: SvGateTools,
    *,
    unreset_table_override: set[str] | None = None,
) -> dict[str, object]:
    """Prove unbounded 1-step inductive refinement on Yosys-synthesized SystemVerilog."""

    z3 = _load_z3()
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="pyc_yosys_smt2_") as tmp_name:
        tmp = Path(tmp_name)
        smt_texts: dict[str, str] = {}
        for label, sv_dir, mod_name in (
            ("before", before_sv_dir, "pyc_before"),
            ("after", after_sv_dir, "pyc_after"),
        ):
            files, top = _prepare_yosys_bundle(
                sv_dir, tmp / label, tools.verilog_include_dir
            )
            smt_path = tmp / f"{mod_name}.smt2"
            script = (
                "read_verilog -sv -DSYNTHESIS "
                + " ".join(str(p) for p in files)
                + f"; hierarchy -check -top {top}; proc; flatten; opt; memory -nordff; opt; "
                f"dffunmap; rename {top} {mod_name}; write_smt2 -wires {smt_path}"
            )
            completed = subprocess.run(
                [str(tools.yosys), "-q", "-p", script],
                text=True,
                capture_output=True,
                check=False,
            )
            if completed.returncode != 0:
                raise RuntimeError(
                    f"Yosys write_smt2 failed ({label}): {completed.stderr.strip()}"
                )
            smt_texts[label] = smt_path.read_text(encoding="utf-8")

    in_b, out_b, reg_b = _parse_yosys_smt2_meta(smt_texts["before"])
    in_a, out_a, reg_a = _parse_yosys_smt2_meta(smt_texts["after"])
    if in_b != in_a or out_b != out_a:
        raise ValueError("emitted SystemVerilog top-level port signatures differ")

    rst_ports = [p for p in in_b if "727374" in p or p == "rst"]
    if len(rst_ports) != 1:
        raise ValueError(f"expected exactly one reset input port, got {rst_ports}")
    rst_port = rst_ports[0]

    unreset_tables = (
        unreset_table_override
        if unreset_table_override is not None
        else _discover_reset_none_tables(after_sv_dir)
    )
    rel_smt, rel_kind = _build_sv_refinement_formula(reg_b, reg_a, unreset_tables)

    non_clk_inputs = [p for p in sorted(in_b) if "636c6b" not in p and p != "clk"]
    common = [
        smt_texts["before"],
        smt_texts["after"],
        "(define-fun same_inputs ((sb |pyc_before_s|) (sa |pyc_after_s|)) Bool (and",
        *[
            f"  (= (|pyc_before_n {inp}| sb) (|pyc_after_n {inp}| sa))"
            for inp in non_clk_inputs
        ],
        "))",
        "(define-fun same_outputs ((sb |pyc_before_s|) (sa |pyc_after_s|)) Bool (and",
        *[
            f"  (= (|pyc_before_n {out}| sb) (|pyc_after_n {out}| sa))"
            for out in sorted(out_b)
        ],
        "))",
        rel_smt,
        "(declare-fun sb_raw () |pyc_before_s|)",
        "(declare-fun sa_raw () |pyc_after_s|)",
        "(declare-fun sb0 () |pyc_before_s|)",
        "(declare-fun sa0 () |pyc_after_s|)",
        "(declare-fun sb1 () |pyc_before_s|)",
        "(declare-fun sa1 () |pyc_after_s|)",
    ]

    # Base case: completely arbitrary ASIC power-on states + 1 synchronous reset pulse!
    # Untouched native sub-primitive memories (e.g. `pyc_instance_fifo.storage[k]`) are
    # identical hardware in `before` and `after`, whereas all rewritten `.pyc_reset_kind(0)`
    # `dffe` storage lanes remain completely independent/unconstrained between `sb_raw` and `sa_raw`.
    shared_submem_eq = [
        f"(assert (= (|pyc_before_n {reg}| sb_raw) (|pyc_after_n {reg}| sa_raw)))"
        for reg in sorted(set(reg_b) & set(reg_a))
        if ".storage[" in reg
    ]
    base_query = "\n".join(
        common
        + [
            "(assert (|pyc_before_h| sb_raw))",
            "(assert (|pyc_after_h| sa_raw))",
            "(assert (|pyc_before_h| sb0))",
            "(assert (|pyc_after_h| sa0))",
            *shared_submem_eq,
            "(assert (same_inputs sb_raw sa_raw))",
            f"(assert (|pyc_before_n {rst_port}| sb_raw))",
            "(assert (|pyc_before_t| sb_raw sb0))",
            "(assert (|pyc_after_t| sa_raw sa0))",
            "(assert (not (R sb0 sa0)))",
        ]
    )

    # Inductive step: R(sb0, sa0) /\ same_inputs (including free mid-run pyc_rst!) => out_eq /\ R'
    step_query = "\n".join(
        common
        + [
            "(assert (R sb0 sa0))",
            "(assert (|pyc_before_h| sb0))",
            "(assert (|pyc_after_h| sa0))",
            "(assert (|pyc_before_h| sb1))",
            "(assert (|pyc_after_h| sa1))",
            "(assert (same_inputs sb0 sa0))",
            "(assert (|pyc_before_t| sb0 sb1))",
            "(assert (|pyc_after_t| sa0 sa1))",
            "(assert (not (and (same_outputs sb0 sa0) (R sb1 sa1))))",
        ]
    )

    s_base = z3.Solver()
    s_base.from_string(base_query)
    res_base = str(s_base.check())

    s_step = z3.Solver()
    s_step.from_string(step_query)
    res_step = str(s_step.check())

    proved = res_base == "unsat" and res_step == "unsat"
    return {
        "status": "PROVED" if proved else "REJECTED",
        "relation": rel_kind,
        "base_case": res_base,
        "inductive_step": res_step,
        "registers_before": len(reg_b),
        "registers_after": len(reg_a),
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def prove_sv_fault_injection_rejected(
    before_sv_dir: Path,
    after_sv_dir: Path,
    tools: SvGateTools,
) -> dict[str, object]:
    """Corrupt 1 control/reset rule in emitted ``after`` SV and verify fail-closed rejection."""

    unreset_tables = _discover_reset_none_tables(after_sv_dir)
    with tempfile.TemporaryDirectory(prefix="pyc_sv_fault_") as tmp_name:
        corrupted = Path(tmp_name) / "after_corrupted"
        shutil.copytree(after_sv_dir, corrupted)
        generated = json.loads(
            (corrupted / "generated.json").read_text(encoding="utf-8")
        )
        mutated_desc = ""
        for row in generated["files"]:
            if row["role"] != "rtl" or row["path"] == "design_top.sv":
                continue
            p = corrupted / row["path"]
            txt = p.read_text(encoding="utf-8")
            if ".pyc_reset_kind(1)" in txt:
                # Bug: accidentally strip synchronous reset from a control/mask/pointer register!
                txt_bad = txt.replace(".pyc_reset_kind(1)", ".pyc_reset_kind(0)", 1)
                p.write_text(txt_bad, encoding="utf-8")
                mutated_desc = (
                    f"{row['path']}: stripped .pyc_reset_kind(1)->0 on control register"
                )
                break
        if not mutated_desc:
            raise RuntimeError(
                "unable to locate a control register in emitted SV for fault injection"
            )

        res = prove_yosys_smt2_inductive_refinement(
            before_sv_dir,
            corrupted,
            tools,
            unreset_table_override=unreset_tables,
        )
        return {
            "fault_injected": mutated_desc,
            "detected": res["status"] == "REJECTED",
            "proof_result": res,
        }


def run_iverilog_four_state_lockstep(
    before_sv_dir: Path,
    after_sv_dir: Path,
    tools: SvGateTools,
    *,
    cycles: int = 600,
) -> dict[str, object]:
    """Run 4-state (``'x``-initialized + mid-run ``pyc_rst``) Icarus Verilog lockstep co-sim."""

    t0 = time.perf_counter()
    gen_b = json.loads((before_sv_dir / "generated.json").read_text(encoding="utf-8"))
    gen_a = json.loads((after_sv_dir / "generated.json").read_text(encoding="utf-8"))
    rtl_b = [
        (row["path"], (before_sv_dir / row["path"]).read_text(encoding="utf-8"))
        for row in gen_b["files"]
        if row["role"] == "rtl"
    ]
    rtl_a = [
        (row["path"], (after_sv_dir / row["path"]).read_text(encoding="utf-8"))
        for row in gen_a["files"]
        if row["role"] == "rtl"
    ]

    all_b_text = "\n".join(t for _, t in rtl_b)
    declared_b_mods = sorted(
        set(re.findall(r"\bmodule\s+(\w+)\b", all_b_text)),
        key=len,
        reverse=True,
    )

    # Parse top-level ports from `after`'s `design_top.sv` (`module pyc_root (...)`).
    design_top_a = next(t for p, t in rtl_a if p == "design_top.sv")
    m_root = re.search(r"module\s+pyc_root\s*\((.*?)\)\s*;", design_top_a, re.S)
    if not m_root:
        raise ValueError("cannot parse module pyc_root port header in design_top.sv")

    # Resolve struct widths in `design_top.sv` so testbench drives packed vectors cleanly.
    type_widths: dict[str, int] = {}
    for m in re.finditer(
        r"typedef\s+struct\s+packed\s*\{([^}]*)\}\s*(\w+)\s*;",
        design_top_a,
        re.S,
    ):
        body, name = m.group(1), m.group(2)
        w = 0
        for raw_line in body.splitlines():
            line = raw_line.strip().rstrip(";").strip()
            if not line:
                continue
            lm = re.match(r"logic\s*\[\((.+)\)-1:0\]\s+\w+$", line)
            if lm:
                w += _safe_eval_int_expr(lm.group(1))
            else:
                tm = re.match(r"(?:pycircuit_types::)?(\w+)\s+\w+$", line)
                if tm:
                    w += type_widths[tm.group(1)]
        type_widths[name] = w
        type_widths[f"pycircuit_types::{name}"] = w

    in_ports: list[tuple[str, int, str | None]] = []
    out_ports: list[tuple[str, int, str | None]] = []
    for raw_decl in m_root.group(1).split(","):
        decl = " ".join(raw_decl.strip().split())
        if not decl:
            continue
        pm_vec = re.match(
            r"(input|output)\s+wire\s+logic\s*\[\((.+)\)-1:0\]\s+(\w+)$", decl
        )
        if pm_vec:
            direction, w_expr, pname = pm_vec.groups()
            target = in_ports if direction == "input" else out_ports
            target.append((pname, _safe_eval_int_expr(w_expr), None))
            continue
        pm_struct = re.match(
            r"(input|output)\s+wire\s+(pycircuit_types::\w+)\s+(\w+)$", decl
        )
        if pm_struct:
            direction, st_name, pname = pm_struct.groups()
            target = in_ports if direction == "input" else out_ports
            target.append((pname, type_widths[st_name], st_name))
            continue
        raise ValueError(f"unrecognized pyc_root port declaration: {decl!r}")

    clk_port = next(n for n, _, _ in in_ports if "636c6b" in n)
    rst_port = next(n for n, _, _ in in_ports if "727374" in n)
    stim_ports = [(n, w, st) for n, w, st in in_ports if n not in {clk_port, rst_port}]
    total_stim_bits = max(1, sum(w for _, w, _ in stim_ports))
    n_words = (total_stim_bits + 31) // 32

    with tempfile.TemporaryDirectory(prefix="pyc_iverilog_4state_") as tmp_name:
        tmp = Path(tmp_name)
        compile_files: list[str] = [
            str(tools.verilog_include_dir / "dff.v"),
            str(tools.verilog_include_dir / "dffe.v"),
            str(tools.verilog_include_dir / "fifo.v"),
        ]
        for rel, text in rtl_b:
            prefixed = re.sub(r"\bpycircuit_types\b", "before_pycircuit_types", text)
            for mod in declared_b_mods:
                prefixed = re.sub(rf"\b{re.escape(mod)}\b", f"before_{mod}", prefixed)
            dst = tmp / "before" / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(prefixed, encoding="utf-8")
            compile_files.append(str(dst))
        for rel, text in rtl_a:
            dst = tmp / "after" / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(text, encoding="utf-8")
            compile_files.append(str(dst))

        tb_lines = [
            "`timescale 1ns/1ps",
            "module lockstep_tb;",
            "  logic clk = 1'b0;",
            "  logic rst = 1'b1;",
            f"  logic [{n_words * 32 - 1}:0] rand_bus = '0;",
            "  int unsigned lfsr = 32'hC0DEC0DE;",
            "  int unsigned mismatches = 0;",
            "  int unsigned x_leaks = 0;",
        ]
        b_conns = [f".{clk_port}(clk)", f".{rst_port}(rst)"]
        a_conns = [f".{clk_port}(clk)", f".{rst_port}(rst)"]
        bit_offset = 0
        for pname, width, st_name in stim_ports:
            tb_lines.append(f"  logic [{width - 1}:0] stim_{pname} = '0;")
            if st_name is None:
                b_conns.append(f".{pname}(stim_{pname})")
                a_conns.append(f".{pname}(stim_{pname})")
            else:
                b_st = st_name.replace("pycircuit_types::", "before_pycircuit_types::")
                tb_lines.append(f"  {b_st} b_in_{pname};")
                tb_lines.append(f"  {st_name} a_in_{pname};")
                tb_lines.append(f"  assign b_in_{pname} = stim_{pname};")
                tb_lines.append(f"  assign a_in_{pname} = stim_{pname};")
                b_conns.append(f".{pname}(b_in_{pname})")
                a_conns.append(f".{pname}(a_in_{pname})")
            bit_offset += width

        for pname, width, st_name in out_ports:
            if st_name is None:
                tb_lines.append(f"  wire logic [{width - 1}:0] b_out_{pname};")
                tb_lines.append(f"  wire logic [{width - 1}:0] a_out_{pname};")
                b_conns.append(f".{pname}(b_out_{pname})")
                a_conns.append(f".{pname}(a_out_{pname})")
            else:
                b_st = st_name.replace("pycircuit_types::", "before_pycircuit_types::")
                tb_lines.append(f"  {b_st} b_raw_{pname};")
                tb_lines.append(f"  {st_name} a_raw_{pname};")
                tb_lines.append(
                    f"  wire logic [{width - 1}:0] b_out_{pname} = b_raw_{pname};"
                )
                tb_lines.append(
                    f"  wire logic [{width - 1}:0] a_out_{pname} = a_raw_{pname};"
                )
                b_conns.append(f".{pname}(b_raw_{pname})")
                a_conns.append(f".{pname}(a_raw_{pname})")

        tb_lines.append(f"  before_pyc_root u_before ({', '.join(b_conns)});")
        tb_lines.append(f"  pyc_root u_after ({', '.join(a_conns)});")
        tb_lines.extend(
            [
                "  initial begin",
                f"    for (int cyc = 0; cyc < {cycles}; cyc = cyc + 1) begin",
                "      clk = 1'b0;",
                f"      rst = (cyc < 3) || (cyc == {cycles // 3}) || (cyc == {(2 * cycles) // 3});",
                f"      for (int w = 0; w < {n_words}; w = w + 1) begin",
                "        lfsr = {lfsr[30:0], lfsr[31] ^ lfsr[21] ^ lfsr[1] ^ lfsr[0]};",
                "        rand_bus[w * 32 +: 32] = lfsr;",
                "      end",
            ]
        )
        bit_offset = 0
        for pname, width, _ in stim_ports:
            if pname in {"clear", "begin", "flush"} and width == 1:
                # Pulse synchronous clear/epoch-begin periodically rather than 50% of cycles
                # so queues/tables fill up, wrap around, and exercise deep state!
                tb_lines.append(
                    f"      stim_{pname} = ((cyc == 90) || (cyc == 190) || (cyc == 360)) ? 1'b1 : 1'b0;"
                )
            else:
                tb_lines.append(
                    f"      stim_{pname} = rand_bus[{bit_offset} +: {width}];"
                )
            bit_offset += width

        tb_lines.append("      #5;")
        tb_lines.append("      if (!rst) begin")
        for pname, _, _ in out_ports:
            tb_lines.append(
                f"        if (b_out_{pname} !== a_out_{pname}) begin mismatches = mismatches + 1; end"
            )
            tb_lines.append(
                f"        if ((^a_out_{pname}) === 1'bx) begin x_leaks = x_leaks + 1; end"
            )
        tb_lines.extend(
            [
                "      end",
                "      clk = 1'b1;",
                "      #5;",
                "    end",
                '    $display("LOCKSTEP_SUMMARY cycles=%0d mismatches=%0d x_leaks=%0d", '
                f"{cycles}, mismatches, x_leaks);",
                "    $finish;",
                "  end",
                "endmodule",
                "",
            ]
        )

        tb_path = tmp / "lockstep_tb.sv"
        tb_path.write_text("\n".join(tb_lines), encoding="utf-8")
        vvp_bin = tmp / "lockstep.vvp"
        comp = subprocess.run(
            [
                str(tools.iverilog),
                "-g2012",
                "-s",
                "lockstep_tb",
                "-o",
                str(vvp_bin),
                *compile_files,
                str(tb_path),
            ],
            text=True,
            capture_output=True,
            check=False,
        )
        if comp.returncode != 0:
            raise RuntimeError(f"iverilog failed: {comp.stderr.strip()}")
        sim = subprocess.run(
            [str(tools.vvp), str(vvp_bin)],
            text=True,
            capture_output=True,
            check=False,
        )
        if sim.returncode != 0:
            raise RuntimeError(f"vvp failed: {sim.stderr.strip()}")

    m_sum = re.search(
        r"LOCKSTEP_SUMMARY cycles=(\d+) mismatches=(\d+) x_leaks=(\d+)",
        sim.stdout,
    )
    if not m_sum:
        raise RuntimeError(f"missing LOCKSTEP_SUMMARY in vvp output: {sim.stdout!r}")
    mismatches = int(m_sum.group(2))
    x_leaks = int(m_sum.group(3))
    physical_fault = "PYCIRCUIT_PHYSICAL_FAULT" in sim.stdout
    passed = mismatches == 0 and x_leaks == 0 and not physical_fault
    return {
        "status": "PASS" if passed else "FAIL",
        "cycles": int(m_sum.group(1)),
        "mismatches": mismatches,
        "x_leaks": x_leaks,
        "physical_fault": physical_fault,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def verify_builtin_fifo_sv(
    tools: SvGateTools,
    *,
    depth: int = 8,
    width: int = 16,
    ready_policy: int = 0,
) -> dict[str, object]:
    """Formally prove ``include/verilog/fifo.v`` refines a canonical shift-FIFO in Yosys + Z3."""

    z3 = _load_z3()
    t0 = time.perf_counter()
    cnt_w = max(2, depth.bit_length() + 1)
    ptr_w = max(1, (depth - 1).bit_length())
    aw = max(cnt_w, ptr_w) + 1

    ref_lines = [
        "module ref_shift_fifo (",
        "  input wire clk,",
        "  input wire rst,",
        "  input wire in_valid,",
        f"  input wire [{width - 1}:0] in_data,",
        "  input wire out_ready,",
        "  output wire in_ready,",
        "  output wire out_valid,",
        f"  output wire [{width - 1}:0] out_data",
        ");",
        f"  reg [{cnt_w - 1}:0] count;",
    ]
    for i in range(depth):
        ref_lines.append(f"  reg [{width - 1}:0] s{i};")
    ref_lines.append("  assign out_valid = (count != 0);")
    ref_lines.append("  wire pop = out_valid & out_ready;")
    if ready_policy == 0:
        ref_lines.append(f"  assign in_ready = (count < {depth});")
    else:
        ref_lines.append(f"  assign in_ready = (count < {depth}) | pop;")
    ref_lines.append("  wire push = in_valid & in_ready;")
    ref_lines.append(f"  assign out_data = out_valid ? s0 : {width}'d0;")
    for i in range(depth):
        nxt = f"s{i + 1}" if i + 1 < depth else f"{width}'d0"
        ref_lines.append(f"  wire [{width - 1}:0] ap{i} = pop ? {nxt} : s{i};")
    ref_lines.append(f"  wire [{cnt_w - 1}:0] ins_idx = pop ? (count - 1'b1) : count;")
    ref_lines.append("  always @(posedge clk) begin")
    ref_lines.append("    if (rst) begin")
    ref_lines.append("      count <= '0;")
    for i in range(depth):
        ref_lines.append(f"      s{i} <= '0;")
    ref_lines.append("    end else begin")
    for i in range(depth):
        ref_lines.append(
            f"      s{i} <= (push && (ins_idx == {cnt_w}'d{i})) ? in_data : ap{i};"
        )
    ref_lines.extend(
        [
            "      if (push && !pop) count <= count + 1'b1;",
            "      else if (!push && pop) count <= count - 1'b1;",
            "    end",
            "  end",
            "endmodule",
            "",
        ]
    )

    dut_wrapper = "\n".join(
        [
            "module dut_fifo_wrap (",
            "  input wire clk,",
            "  input wire rst,",
            "  input wire in_valid,",
            f"  input wire [{width - 1}:0] in_data,",
            "  input wire out_ready,",
            "  output wire in_ready,",
            "  output wire out_valid,",
            f"  output wire [{width - 1}:0] out_data",
            ");",
            "  wire local_cap, local_err;",
            f"  fifo #(.PYC_T_BITS({width}), .DEPTH({depth}), .READY_POLICY({ready_policy}), "
            ".AVAILABILITY_LATENCY(64'd1), .pyc_physical(1'b1)) u_fifo (",
            "    .clk(clk), .rst(rst), .in_valid(in_valid), .in_data(in_data),",
            "    .out_ready(out_ready), .in_ready(in_ready), .out_valid(out_valid),",
            "    .out_data(out_data), .local_capacity(local_cap), .pyc_phase(3'd0),",
            "    .pyc_root_commit_ok(1'b1), .pyc_local_error(local_err)",
            "  );",
            "endmodule",
            "",
        ]
    )

    with tempfile.TemporaryDirectory(prefix="pyc_builtin_fifo_sv_") as tmp_name:
        tmp = Path(tmp_name)
        fifo_sv = tmp / "fifo.sv"
        fifo_sv.write_text(
            _adapt_primitive_for_yosys(
                (tools.verilog_include_dir / "fifo.v").read_text(encoding="utf-8")
            ),
            encoding="utf-8",
        )
        ref_sv = tmp / "ref.sv"
        ref_sv.write_text("\n".join(ref_lines), encoding="utf-8")
        dut_sv = tmp / "dut.sv"
        dut_sv.write_text(dut_wrapper, encoding="utf-8")

        ref_smt = tmp / "ref.smt2"
        dut_smt = tmp / "dut.smt2"
        for files, top, out_p in (
            ([ref_sv], "ref_shift_fifo", ref_smt),
            ([fifo_sv, dut_sv], "dut_fifo_wrap", dut_smt),
        ):
            script = (
                "read_verilog -sv -DSYNTHESIS "
                + " ".join(str(p) for p in files)
                + f"; hierarchy -check -top {top}; proc; flatten; opt; memory -nordff; opt; "
                f"dffunmap; write_smt2 -wires {out_p}"
            )
            comp = subprocess.run(
                [str(tools.yosys), "-q", "-p", script],
                text=True,
                capture_output=True,
                check=False,
            )
            if comp.returncode != 0:
                raise RuntimeError(f"Yosys fifo.v export failed: {comp.stderr.strip()}")
        ref_txt = ref_smt.read_text(encoding="utf-8")
        dut_txt = dut_smt.read_text(encoding="utf-8")

    _, _, dut_regs = _parse_yosys_smt2_meta(dut_txt)
    rd_reg = next(r for r in dut_regs if r.endswith(".rd"))
    wr_reg = next(r for r in dut_regs if r.endswith(".wr"))
    cnt_reg = next(r for r in dut_regs if r.endswith(".count"))
    init_reg = next((r for r in dut_regs if r.endswith(".initialized")), None)
    storage_regs = {
        int(m.group(1)): r
        for r in dut_regs
        if (m := re.search(r"storage\[(\d+)\]$", r)) is not None
    }
    if len(storage_regs) != depth:
        raise RuntimeError(
            f"expected {depth} flattened storage registers in fifo.v, got {sorted(dut_regs)}"
        )

    dut_cnt_w = dut_regs[cnt_reg]
    dut_ptr_w = dut_regs[rd_reg]
    aw = max(cnt_w, dut_cnt_w, dut_ptr_w) + 1

    def dut_slot(idx_bv: str) -> str:
        acc = f"(|dut_fifo_wrap_n {storage_regs[0]}| sd)"
        for k in range(1, depth):
            acc = (
                f"(ite (= {idx_bv} (_ bv{k} {aw})) "
                f"(|dut_fifo_wrap_n {storage_regs[k]}| sd) {acc})"
            )
        return acc

    common = [
        ref_txt,
        dut_txt,
        "(define-fun same_inputs ((sr |ref_shift_fifo_s|) (sd |dut_fifo_wrap_s|)) Bool (and",
        *[
            f"  (= (|ref_shift_fifo_n {p}| sr) (|dut_fifo_wrap_n {p}| sd))"
            for p in ("rst", "in_valid", "in_data", "out_ready")
        ],
        "))",
        "(define-fun same_outputs ((sr |ref_shift_fifo_s|) (sd |dut_fifo_wrap_s|)) Bool (and",
        *[
            f"  (= (|ref_shift_fifo_n {p}| sr) (|dut_fifo_wrap_n {p}| sd))"
            for p in ("in_ready", "out_valid", "out_data")
        ],
        "))",
        "(define-fun R ((sr |ref_shift_fifo_s|) (sd |dut_fifo_wrap_s|)) Bool",
        f"  (let ((cnt_r ((_ zero_extend {aw - cnt_w}) (|ref_shift_fifo_n count| sr)))",
        f"        (cnt_d ((_ zero_extend {aw - dut_cnt_w}) (|dut_fifo_wrap_n {cnt_reg}| sd)))",
        f"        (rd ((_ zero_extend {aw - dut_ptr_w}) (|dut_fifo_wrap_n {rd_reg}| sd)))",
        f"        (wr ((_ zero_extend {aw - dut_ptr_w}) (|dut_fifo_wrap_n {wr_reg}| sd))))",
        "  (and",
        *([f"    (|dut_fifo_wrap_n {init_reg}| sd)"] if init_reg is not None else []),
        "    (= cnt_r cnt_d)",
        f"    (bvule cnt_d (_ bv{depth} {aw}))",
        f"    (bvult rd (_ bv{depth} {aw}))",
        f"    (bvult wr (_ bv{depth} {aw}))",
        f"    (= (ite (bvuge (bvadd rd cnt_d) (_ bv{depth} {aw})) "
        f"(bvsub (bvadd rd cnt_d) (_ bv{depth} {aw})) (bvadd rd cnt_d)) wr)",
    ]
    for i in range(depth):
        phys = (
            f"(ite (bvuge (bvadd rd (_ bv{i} {aw})) (_ bv{depth} {aw})) "
            f"(bvsub (bvadd rd (_ bv{i} {aw})) (_ bv{depth} {aw})) "
            f"(bvadd rd (_ bv{i} {aw})))"
        )
        common.append(
            f"    (=> (bvult (_ bv{i} {aw}) cnt_d) "
            f"(= (|ref_shift_fifo_n s{i}| sr) {dut_slot(phys)}))"
        )
    common.extend(
        [
            "  )))",
            "(declare-fun sr_raw () |ref_shift_fifo_s|)",
            "(declare-fun sd_raw () |dut_fifo_wrap_s|)",
            "(declare-fun sr0 () |ref_shift_fifo_s|)",
            "(declare-fun sd0 () |dut_fifo_wrap_s|)",
            "(declare-fun sr1 () |ref_shift_fifo_s|)",
            "(declare-fun sd1 () |dut_fifo_wrap_s|)",
        ]
    )

    base_q = "\n".join(
        common
        + [
            "(assert (|ref_shift_fifo_h| sr_raw))",
            "(assert (|dut_fifo_wrap_h| sd_raw))",
            "(assert (|ref_shift_fifo_h| sr0))",
            "(assert (|dut_fifo_wrap_h| sd0))",
            "(assert (same_inputs sr_raw sd_raw))",
            "(assert (|ref_shift_fifo_n rst| sr_raw))",
            "(assert (|ref_shift_fifo_t| sr_raw sr0))",
            "(assert (|dut_fifo_wrap_t| sd_raw sd0))",
            "(assert (not (R sr0 sd0)))",
        ]
    )
    step_q = "\n".join(
        common
        + [
            "(assert (R sr0 sd0))",
            "(assert (|ref_shift_fifo_h| sr0))",
            "(assert (|dut_fifo_wrap_h| sd0))",
            "(assert (|ref_shift_fifo_h| sr1))",
            "(assert (|dut_fifo_wrap_h| sd1))",
            "(assert (same_inputs sr0 sd0))",
            "(assert (|ref_shift_fifo_t| sr0 sr1))",
            "(assert (|dut_fifo_wrap_t| sd0 sd1))",
            "(assert (not (and (same_outputs sr0 sd0) (R sr1 sd1))))",
        ]
    )

    sb = z3.Solver()
    sb.from_string(base_q)
    rb = str(sb.check())
    ss = z3.Solver()
    ss.from_string(step_q)
    rs = str(ss.check())
    proved = rb == "unsat" and rs == "unsat"
    return {
        "status": "PROVED" if proved else "REJECTED",
        "depth": depth,
        "width": width,
        "ready_policy": ready_policy,
        "base_case": rb,
        "inductive_step": rs,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def _render_epoch_flush_table_source() -> str:
    return (
        "import pycircuit as ac\n\n"
        "@ac.module\n"
        "def EpochFlushTable(\n"
        "    flush: ac.u1,\n"
        "    we: ac.u1,\n"
        "    idx: ac.u4,\n"
        "    din: ac.u16,\n"
        ") -> ac.u16:\n"
        "    seen: ac.bits[16] = 0\n"
        "    payloads: ac.table[16, ac.u16] = 0\n"
        "    unseen = ((seen >> idx) & 1) == 0\n"
        "    out = 0 if unseen else payloads[idx]\n\n"
        "    @ac.rule\n"
        "    def update() -> None:\n"
        "        if flush:\n"
        "            seen = 0\n"
        "            payloads = 0\n"
        "        elif we:\n"
        "            one: ac.bits[16] = 1\n"
        "            seen = seen | (one << idx)\n"
        "            payloads[idx] = din\n\n"
        "    return out\n"
    )


def run_full_sv_verification_suite(
    repo_root: Path | None = None,
    *,
    sim_cycles: int = 600,
) -> dict[str, object]:
    """Run the complete Direction B end-to-end C++ MLIR -> Physical SV formal & 4-state gate."""

    t0 = time.perf_counter()
    auto_root = (
        repo_root if repo_root is not None else Path(__file__).resolve().parents[3]
    )
    tools = discover_sv_gate_tools(auto_root)
    if tools is None:
        raise RuntimeError(
            "SV verification suite requires yosys, iverilog, vvp, and include/verilog"
        )

    from .__main__ import _render_shift_fifo_source

    cases_report: list[dict[str, object]] = []
    with tempfile.TemporaryDirectory(prefix="pyc_sv_gate_suite_") as tmp_name:
        tmp = Path(tmp_name)

        wse_dir = auto_root / "designs" / "wse" / "wse-lite" / "model"
        epoch_file = tmp / "epoch_flush.py"
        epoch_file.write_text(_render_epoch_flush_table_source(), encoding="utf-8")
        fifo8_file = tmp / "fifo8.py"
        fifo8_file.write_text(_render_shift_fifo_source(8, 16), encoding="utf-8")
        fifo12_file = tmp / "fifo12.py"
        fifo12_file.write_text(_render_shift_fifo_source(12, 24), encoding="utf-8")
        fifo16_file = tmp / "fifo16.py"
        fifo16_file.write_text(_render_shift_fifo_source(16, 32), encoding="utf-8")

        specs = [
            (
                "WseLiteReceive_R4",
                [wse_dir / "config.py", wse_dir / "types.py", wse_dir / "rx.py"],
                wse_dir,
                "rx.Receive",
                "balanced",
            ),
            (
                "EpochFlushTable_R4",
                [epoch_file],
                tmp,
                "epoch_flush.EpochFlushTable",
                "balanced",
            ),
            (
                "ShiftFifo8x16_R2_Pow2",
                [fifo8_file],
                tmp,
                "fifo8.ShiftFifo",
                "balanced",
            ),
            (
                "ShiftFifo12x24_R2_NonPow2",
                [fifo12_file],
                tmp,
                "fifo12.ShiftFifo",
                "balanced",
            ),
            (
                "ShiftFifo16x32_R2_Fmax",
                [fifo16_file],
                tmp,
                "fifo16.ShiftFifo",
                "fmax",
            ),
        ]

        for name, srcs, sroot, top, goal in specs:
            case_dir = tmp / name
            pair = compile_and_emit_sv_pair(
                srcs,
                source_root=sroot,
                top=top,
                out_dir=case_dir,
                optimization_goal=goal,
            )
            before_sv = Path(pair["before_sv"])  # type: ignore[arg-type]
            after_sv = Path(pair["after_sv"])  # type: ignore[arg-type]
            yosys_audit = audit_yosys_gate_synthesis(before_sv, after_sv, tools)
            smt_proof = prove_yosys_smt2_inductive_refinement(
                before_sv, after_sv, tools
            )
            fault_check = prove_sv_fault_injection_rejected(before_sv, after_sv, tools)
            lockstep = run_iverilog_four_state_lockstep(
                before_sv, after_sv, tools, cycles=sim_cycles
            )
            cases_report.append(
                {
                    "subject": name,
                    "top": top,
                    "optimization_goal": goal,
                    "gfir_changed": pair["gfir_changed"],
                    "reset_none_instances": pair["reset_none_instances"],
                    "uninitialized_instances": pair["uninitialized_instances"],
                    "yosys_gate_audit": yosys_audit,
                    "yosys_z3_inductive_proof": smt_proof,
                    "sv_fault_injection": fault_check,
                    "iverilog_four_state_lockstep": lockstep,
                }
            )

        builtin_fifo_proofs = [
            verify_builtin_fifo_sv(tools, depth=8, width=16, ready_policy=0),
            verify_builtin_fifo_sv(tools, depth=8, width=16, ready_policy=1),
            verify_builtin_fifo_sv(tools, depth=6, width=16, ready_policy=1),
        ]

    all_passed = all(
        c["gfir_changed"] is True
        and int(c["yosys_gate_audit"]["sync_reset_ff_delta"]) < 0  # type: ignore[index]
        and c["yosys_z3_inductive_proof"]["status"] == "PROVED"  # type: ignore[index]
        and c["sv_fault_injection"]["detected"] is True  # type: ignore[index]
        and c["iverilog_four_state_lockstep"]["status"] == "PASS"  # type: ignore[index]
        for c in cases_report
    ) and all(p["status"] == "PROVED" for p in builtin_fifo_proofs)

    return {
        "schema": SV_GATE_SCHEMA,
        "overall_pass": all_passed,
        "tools": {
            "yosys": str(tools.yosys),
            "iverilog": str(tools.iverilog),
            "vvp": str(tools.vvp),
            "verilog_include_dir": str(tools.verilog_include_dir),
        },
        "cases": cases_report,
        "builtin_ac_queue_fifo_sv_proofs": builtin_fifo_proofs,
        "total_elapsed_s": round(time.perf_counter() - t0, 3),
    }
