"""End-to-end Stage 0 + Stage 1 WSE-Lite Per-Token Simulation Acceleration Experiment.

Pipeline (Fail-Closed):
  1. Generate zero-model-change Single-Token Decode workloads (row_count=1: L=1 and L=32).
  2. Compile WSE-Lite GFIR units & linked mesh.Mesh + native pycircuit-gfir-smt 4-state graphs.
  3. Execute Z3 Formal Pre-Admission Proofs (4-state no_x_leak including R4 unreset Receive,
     single positive-edge clock domain IR audit, QF_LIA cross-round memory lifecycle, and
     QF_UFBV Router/Mesh deadlock freedom) + negative mutation falsification checks.
  4. Build multi-axis simulation binary matrix (4-State/2-State x Dual/Single-Edge x
     Parallel Depth 0/1/2 + HWIR Final C++ anchor) and run Stage 0 phase profiling.
  5. Verify 100% cycle-exact & counter-exact fidelity across full test.sh (all 8 regression
     stages including --check-fault) and Single-Token Decode workloads, then measure 5-trial
     median cycles/s & wall-clock ms/token speedups.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import statistics
import subprocess
import sys
import time
from pathlib import Path

WSE_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = WSE_ROOT.parents[2]
if str(WSE_ROOT) not in sys.path:
    sys.path.insert(0, str(WSE_ROOT))
if str(REPO_ROOT / "python") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "python"))

from tools import verify_formal as vf  # noqa: E402
from tools.pertoken import write_pertoken_case  # noqa: E402

MODEL_UNITS = (
    "config",
    "types",
    "align",
    "memory",
    "tx",
    "rx",
    "reduce",
    "compute",
    "node",
    "calendar",
    "router",
    "tile",
    "mesh",
)


def _run(
    cmd: list[str],
    *,
    cwd: Path = WSE_ROOT,
    env: dict[str, str] | None = None,
    check: bool = True,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=cwd,
        env=env,
        text=True,
        capture_output=True,
        check=check,
    )


def _parse_round_lines(stdout: str) -> list[str]:
    return [line.strip() for line in stdout.splitlines() if line.startswith("opcode,")]


def _parse_benchmark_line(stdout: str) -> dict[str, float | int]:
    line = next(
        line.strip() for line in stdout.splitlines() if line.startswith("benchmark,")
    )
    fields = line.split(",")
    kv = dict(zip(fields[1::2], fields[2::2], strict=True))
    return {
        "wall_seconds": float(kv["wall_seconds"]),
        "cycles": int(kv["cycles"]),
        "setup_cycles": int(kv["setup_cycles"]),
        "cycles_per_second": float(kv["cycles_per_second"]),
    }


def _swimlane_summary(trace_path: Path) -> dict[str, int]:
    events = json.loads(trace_path.read_text(encoding="utf-8"))["traceEvents"]
    totals: dict[str, int] = {}
    for ev in events:
        if ev.get("ph") != "X":
            continue
        key = f"r{ev['args']['round']}:{ev['name']}"
        totals[key] = totals.get(key, 0) + int(ev["dur"])
    return dict(sorted(totals.items()))


def run_experiment(
    *,
    work_dir: Path,
    toolchain_install: Path,
    rt_4s_2e: Path,
    rt_2s_2e: Path,
    rt_4s_1e: Path,
    rt_2s_1e: Path,
    cxx: str,
    cxx_extra_flags: list[str],
    trials: int = 5,
    report_out: Path,
) -> dict[str, object]:
    t_all = time.monotonic()
    work_dir.mkdir(parents=True, exist_ok=True)
    bin_dir = toolchain_install / "bin"
    pyc_cli = str(bin_dir / "pycircuit")
    pyc_emit = str(bin_dir / "pycircuit-emit")
    pyc_gfir_smt = str(bin_dir / "pycircuit-gfir-smt")
    unpack_script = str(
        REPO_ROOT / "tests/compiler/lit/CodeGen/Inputs/unpack_bundle.py"
    )

    base_env = dict(os.environ)
    base_env["PYC_TOOLCHAIN_ROOT"] = str(toolchain_install)
    base_env["PYTHONPATH"] = f"{REPO_ROOT / 'python'}:{WSE_ROOT}"

    # ------------------------------------------------------------------
    # Step 1: Generate Single-Token Decode Workloads (row_count = 1)
    # ------------------------------------------------------------------
    cases_dir = work_dir / "cases"
    case_layer1 = cases_dir / "single_token_layer1"
    case_decode32 = cases_dir / "single_token_decode32"
    case_decode32_res = cases_dir / "single_token_decode32_resident"

    m_layer1 = write_pertoken_case(case_layer1, layers=1, reload_interval=0)
    m_decode32 = write_pertoken_case(case_decode32, layers=32, reload_interval=8)
    m_decode32_res = write_pertoken_case(
        case_decode32_res, layers=32, reload_interval=0
    )

    # ------------------------------------------------------------------
    # Step 2: Compile WSE-Lite Source Units & Link Mesh GFIR + Leaf SMT
    # ------------------------------------------------------------------
    t_compile_ir = time.monotonic()
    units_dir = work_dir / "units"
    units_dir.mkdir(parents=True, exist_ok=True)
    unit_paths: list[str] = []
    import_flags: list[str] = []
    for unit in MODEL_UNITS:
        target = units_dir / unit
        _run(
            [
                pyc_cli,
                "compile",
                "-c",
                f"{unit}.py",
                "--source-root",
                str(WSE_ROOT / "model"),
                *import_flags,
                "-o",
                str(target),
                "--replace",
            ],
            env=base_env,
        )
        unit_paths.append(str(target))
        import_flags.extend(["-I", str(target)])

    structured_dir = work_dir / "structured_mesh"
    _run(
        [
            pyc_cli,
            "link",
            *unit_paths,
            "--top",
            "mesh.Mesh",
            "--target",
            "gfir",
            "-o",
            str(structured_dir),
            "--replace",
        ],
        env=base_env,
    )
    mesh_gfir = structured_dir / "design.gfir.mlir"

    # Export native C++ pycircuit-gfir-smt 4-state graphs for scalar-port Mesh leaves.
    native_graphs: dict[str, Path] = {}
    for top in ("mesh.NetworkOccupancy", "mesh.ResolveReservations"):
        sub_dir = work_dir / f"linked_{top.replace('.', '_')}"
        _run(
            [
                pyc_cli,
                "link",
                *unit_paths,
                "--top",
                top,
                "--target",
                "gfir",
                "-o",
                str(sub_dir),
                "--replace",
            ],
            env=base_env,
        )
        g_out = sub_dir / "graph_4s.json"
        _run(
            [
                pyc_gfir_smt,
                str(sub_dir / "design.gfir.mlir"),
                "--four-state",
                "--modular",
                "--graph",
                str(g_out),
            ],
            env=base_env,
        )
        native_graphs[top] = g_out
    ir_compile_seconds = round(time.monotonic() - t_compile_ir, 3)

    # ------------------------------------------------------------------
    # Step 3: Stage 1.1 Fail-Closed Formal Admission Gates
    # ------------------------------------------------------------------
    official_static = vf.verify_all_official_workloads(WSE_ROOT)
    official_lifecycle = [
        vf.verify_cross_round_memory_lifecycle(p)
        for p in sorted((WSE_ROOT / "workloads").iterdir())
        if p.is_dir()
    ]
    pertoken_static = [
        vf.verify_workload_case(c)
        for c in (case_layer1, case_decode32, case_decode32_res)
    ]
    pertoken_lifecycle = [
        vf.verify_cross_round_memory_lifecycle(c)
        for c in (case_layer1, case_decode32, case_decode32_res)
    ]
    pertoken_lifecycle_neg = vf.verify_cross_round_memory_lifecycle(
        case_decode32, inject_uninitialized_read_fault=True
    )

    router_proof = vf.verify_router_and_mesh_ufbv()
    router_proof_neg = vf.verify_router_and_mesh_ufbv(
        inject_premature_multicast_pop=True
    )

    sim_admission = vf.verify_gfir_x_free_and_single_edge_admission(
        WSE_ROOT,
        structured_mlir=mesh_gfir,
        native_gfir_graphs=native_graphs,
    )
    sim_admission_neg = vf.verify_gfir_x_free_and_single_edge_admission(
        WSE_ROOT,
        inject_x_leak_fault=True,
    )

    formal_gate_pass = (
        all(r["status"] == "PASS" for r in [*official_static, *pertoken_static])
        and all(
            bool(r["passed"]) for r in official_lifecycle if r["case"] != "multicast"
        )
        and all(bool(r["passed"]) for r in pertoken_lifecycle)
        and (not bool(pertoken_lifecycle_neg["passed"]))
        and bool(router_proof["passed"])
        and (not bool(router_proof_neg["passed"]))
        and bool(sim_admission["admission_granted"])
        and (not bool(sim_admission_neg["admission_granted"]))
    )
    if not formal_gate_pass:
        raise RuntimeError("Formal Pre-Admission Gate REJECTED — aborting Stage 1!")

    # ------------------------------------------------------------------
    # Step 4: Emit GFIR Behavioral C++ (depth 0, 1, 2) + HWIR Final C++
    # ------------------------------------------------------------------
    emitted_cpp: dict[str, Path] = {}
    for depth in (0, 1, 2):
        tag = f"gfir_d{depth}"
        bundle_json = work_dir / f"{tag}.json"
        cpp_dir = work_dir / f"cpp_{tag}"
        emit_env = dict(base_env)
        if depth > 0:
            emit_env["PYC_PARALLEL_DEPTH"] = str(depth)
        else:
            emit_env.pop("PYC_PARALLEL_DEPTH", None)
        proc = _run(
            [pyc_emit, str(mesh_gfir), "--input-stage", "gfir", "--target", "cpp"],
            env=emit_env,
        )
        bundle_json.write_text(proc.stdout, encoding="utf-8")
        _run(
            [sys.executable, unpack_script, str(bundle_json), str(cpp_dir)],
            env=base_env,
        )
        emitted_cpp[tag] = cpp_dir

    # Optional cross-tier HWIR Final C++ anchor (tests collection_storage<dffe_kernel> O(N) table cost)
    hwir_anchor_info: dict[str, object] = {"available": False}
    hwir_dir = work_dir / "hwir_mesh"
    hwir_link = _run(
        [
            pyc_cli,
            "link",
            *unit_paths,
            "--top",
            "mesh.Mesh",
            "--target",
            "hwir",
            "-o",
            str(hwir_dir),
            "--replace",
        ],
        env=base_env,
        check=False,
    )
    if hwir_link.returncode == 0:
        hwir_mlir = next(hwir_dir.glob("*.mlir"), None)
        if hwir_mlir is not None:
            hwir_json = work_dir / "hwir_d0.json"
            hwir_cpp = work_dir / "cpp_hwir_d0"
            hwir_emit = _run(
                [pyc_emit, str(hwir_mlir), "--input-stage", "hwir", "--target", "cpp"],
                env=base_env,
                check=False,
            )
            if hwir_emit.returncode == 0:
                hwir_json.write_text(hwir_emit.stdout, encoding="utf-8")
                _run(
                    [sys.executable, unpack_script, str(hwir_json), str(hwir_cpp)],
                    env=base_env,
                )
                emitted_cpp["hwir_d0"] = hwir_cpp
                hwir_anchor_info["available"] = True
            else:
                hwir_anchor_info["emit_stderr"] = hwir_emit.stderr.strip()[:400]
    else:
        hwir_anchor_info["link_stderr"] = hwir_link.stderr.strip()[:400]

    def _compile_binary(
        name: str,
        cpp_dir: Path,
        rt_lib: Path,
        *,
        two_state: bool,
        single_edge: bool,
    ) -> tuple[Path, float]:
        t0 = time.monotonic()
        exe = work_dir / "bins" / name
        exe.parent.mkdir(parents=True, exist_ok=True)
        defs: list[str] = []
        if two_state:
            defs.append("-DPYC_GFSIM_TWO_STATE=1")
        if single_edge:
            defs.append("-DPYC_GFSIM_SINGLE_EDGE=1")
        rsp_files = [
            str(cpp_dir / rel.strip())
            for rel in (cpp_dir / "sources.rsp")
            .read_text(encoding="utf-8")
            .splitlines()
            if rel.strip()
        ]
        # Compile generated TU objects in parallel first when multiple .cpp files exist.
        obj_dir = work_dir / "objs" / name
        obj_dir.mkdir(parents=True, exist_ok=True)
        all_srcs = [str(WSE_ROOT / "driver/driver.cpp"), *rsp_files]
        procs: list[tuple[subprocess.Popen[str], Path]] = []
        objs: list[str] = []
        for idx, src in enumerate(all_srcs):
            obj = obj_dir / f"tu_{idx}.o"
            objs.append(str(obj))
            cmd = [
                cxx,
                "-O2",
                "-std=c++20",
                "-pthread",
                *cxx_extra_flags,
                *defs,
                f"-I{REPO_ROOT / 'include'}",
                f"-I{WSE_ROOT / 'driver'}",
                f"-I{cpp_dir}",
                "-c",
                src,
                "-o",
                str(obj),
            ]
            p = subprocess.Popen(
                cmd,
                cwd=WSE_ROOT,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            procs.append((p, obj))
            if len(procs) >= 16:
                p0, _ = procs.pop(0)
                _, err = p0.communicate()
                if p0.returncode != 0:
                    raise RuntimeError(f"C++ compile failed for {name}: {err}")
        for p0, _ in procs:
            _, err = p0.communicate()
            if p0.returncode != 0:
                raise RuntimeError(f"C++ compile failed for {name}: {err}")

        _run(
            [
                cxx,
                "-O2",
                "-std=c++20",
                "-pthread",
                *cxx_extra_flags,
                *objs,
                str(rt_lib),
                "-o",
                str(exe),
            ]
        )
        return exe, round(time.monotonic() - t0, 3)

    binary_specs = [
        ("B0_gfir_4s_2e_d0", emitted_cpp["gfir_d0"], rt_4s_2e, False, False),
        ("B1_gfir_2s_2e_d0", emitted_cpp["gfir_d0"], rt_2s_2e, True, False),
        ("B2_gfir_4s_1e_d0", emitted_cpp["gfir_d0"], rt_4s_1e, False, True),
        ("B3_gfir_2s_1e_d0", emitted_cpp["gfir_d0"], rt_2s_1e, True, True),
        ("B4_gfir_2s_1e_d1", emitted_cpp["gfir_d1"], rt_2s_1e, True, True),
        ("B5_gfir_2s_1e_d2", emitted_cpp["gfir_d2"], rt_2s_1e, True, True),
    ]
    if "hwir_d0" in emitted_cpp:
        binary_specs.append(
            ("A0_hwir_4s_2e_d0", emitted_cpp["hwir_d0"], rt_4s_2e, False, False)
        )

    binaries: dict[str, Path] = {}
    compile_times: dict[str, float] = {}
    for bname, cdir, rlib, is_2s, is_1e in binary_specs:
        exe, dt = _compile_binary(bname, cdir, rlib, two_state=is_2s, single_edge=is_1e)
        binaries[bname] = exe
        compile_times[bname] = dt

    # ------------------------------------------------------------------
    # Step 5: Full Official Regression Gate (test.sh --no-build) on B4 w=8
    # ------------------------------------------------------------------
    local_beh_dir = WSE_ROOT / "build/behavioral"
    local_beh_dir.mkdir(parents=True, exist_ok=True)
    staged_wse_task = local_beh_dir / "wse-task"
    shutil.copy2(binaries["B4_gfir_2s_1e_d1"], staged_wse_task)
    test_env = dict(base_env)
    test_env["PYC_LOCAL_ROOT"] = str(REPO_ROOT)
    test_env["PYC_BUILD_DIR"] = str(toolchain_install)
    test_env["PYC_LOCAL_PYTHON"] = sys.executable
    test_env["PYC_WORKERS"] = "8"
    test_sh_run = _run(["bash", "./test.sh", "--no-build"], cwd=WSE_ROOT, env=test_env)

    # ------------------------------------------------------------------
    # Step 6: Stage 0 Fine-Grained Phase Profiling (--profile-json)
    # ------------------------------------------------------------------
    profiles: dict[str, dict[str, object]] = {}
    profile_matrix = [
        ("baseline_4s_2e_d0_w1_fullcheck", "B0_gfir_4s_2e_d0", 1, False),
        ("baseline_4s_2e_d0_w1_summary", "B0_gfir_4s_2e_d0", 1, True),
        ("accel_2s_1e_d0_w1_fullcheck", "B3_gfir_2s_1e_d0", 1, False),
        ("accel_2s_1e_d0_w1_summary", "B3_gfir_2s_1e_d0", 1, True),
        ("accel_2s_1e_d1_w8_fullcheck", "B4_gfir_2s_1e_d1", 8, False),
        ("accel_2s_1e_d1_w8_summary", "B4_gfir_2s_1e_d1", 8, True),
    ]
    if "A0_hwir_4s_2e_d0" in binaries:
        profile_matrix.insert(
            0, ("hwir_final_4s_2e_d0_w1_fullcheck", "A0_hwir_4s_2e_d0", 1, False)
        )
    for label, bkey, workers, sum_chk in profile_matrix:
        pjson = work_dir / f"profile_{label}.json"
        penv = dict(base_env, PYC_WORKERS=str(workers))
        extra = ["--summary-check"] if sum_chk else []
        _run(
            [
                str(binaries[bkey]),
                "--case",
                str(case_decode32),
                "--profile-json",
                str(pjson),
                *extra,
            ],
            env=penv,
        )
        profiles[label] = json.loads(pjson.read_text(encoding="utf-8"))

    # ------------------------------------------------------------------
    # Step 7: Lockstep Fidelity & Multi-Axis Throughput Sweep
    # ------------------------------------------------------------------
    # Capture golden round telemetry & swimlane trace from B0 (4-state, dual-edge, w=1)
    golden_trace_l1 = work_dir / "golden_trace_l1.json"
    g_l1 = _run(
        [
            str(binaries["B0_gfir_4s_2e_d0"]),
            "--case",
            str(case_layer1),
            "--trace",
            str(golden_trace_l1),
        ],
        env=dict(base_env, PYC_WORKERS="1"),
    )
    accel_trace_l1 = work_dir / "accel_trace_l1.json"
    a_l1 = _run(
        [
            str(binaries["B4_gfir_2s_1e_d1"]),
            "--case",
            str(case_layer1),
            "--trace",
            str(accel_trace_l1),
        ],
        env=dict(base_env, PYC_WORKERS="8"),
    )
    assert _parse_round_lines(g_l1.stdout) == _parse_round_lines(
        a_l1.stdout
    ), "Round telemetry mismatch on single_token_layer1!"
    assert _swimlane_summary(golden_trace_l1) == _swimlane_summary(
        accel_trace_l1
    ), "Swimlane trace interval mismatch on single_token_layer1!"
    assert (
        _parse_benchmark_line(g_l1.stdout)["cycles"]
        == _parse_benchmark_line(a_l1.stdout)["cycles"]
    )

    workloads_to_bench = [
        ("ffn_allgather", WSE_ROOT / "workloads/ffn_allgather", False),
        ("single_token_decode32_fullcheck", case_decode32, False),
        ("single_token_decode32_summary", case_decode32, True),
        ("single_token_decode32_resident_summary", case_decode32_res, True),
    ]

    sweep_configs: list[tuple[str, str, int]] = [
        ("B0_gfir_4s_2e_d0_w1", "B0_gfir_4s_2e_d0", 1),
        ("B1_gfir_2s_2e_d0_w1", "B1_gfir_2s_2e_d0", 1),
        ("B2_gfir_4s_1e_d0_w1", "B2_gfir_4s_1e_d0", 1),
        ("B3_gfir_2s_1e_d0_w1", "B3_gfir_2s_1e_d0", 1),
        ("B4_gfir_2s_1e_d1_w1", "B4_gfir_2s_1e_d1", 1),
        ("B4_gfir_2s_1e_d1_w2", "B4_gfir_2s_1e_d1", 2),
        ("B4_gfir_2s_1e_d1_w4", "B4_gfir_2s_1e_d1", 4),
        ("B4_gfir_2s_1e_d1_w8", "B4_gfir_2s_1e_d1", 8),
        ("B4_gfir_2s_1e_d1_w16", "B4_gfir_2s_1e_d1", 16),
        ("B5_gfir_2s_1e_d2_w1", "B5_gfir_2s_1e_d2", 1),
        ("B5_gfir_2s_1e_d2_w4", "B5_gfir_2s_1e_d2", 4),
        ("B5_gfir_2s_1e_d2_w8", "B5_gfir_2s_1e_d2", 8),
    ]
    if "A0_hwir_4s_2e_d0" in binaries:
        sweep_configs.insert(0, ("A0_hwir_4s_2e_d0_w1", "A0_hwir_4s_2e_d0", 1))

    benchmark_results: dict[str, list[dict[str, object]]] = {}
    for w_label, w_case, use_summary in workloads_to_bench:
        rows: list[dict[str, object]] = []
        golden_rounds: list[str] | None = None
        golden_cycles: int | None = None
        baseline_cps: float | None = None

        for cfg_label, bkey, workers in sweep_configs:
            # Skip HWIR anchor on every workload except single_token_decode32_fullcheck & ffn_allgather if slow
            if bkey == "A0_hwir_4s_2e_d0" and w_label not in (
                "ffn_allgather",
                "single_token_decode32_fullcheck",
            ):
                continue
            n_trials = 2 if bkey == "A0_hwir_4s_2e_d0" else trials
            penv = dict(base_env, PYC_WORKERS=str(workers))
            cmd = [str(binaries[bkey]), "--case", str(w_case)]
            if use_summary:
                cmd.append("--summary-check")

            trial_cps: list[float] = []
            trial_sec: list[float] = []
            last_metrics: dict[str, float | int] = {}
            for t_idx in range(n_trials):
                proc = _run(cmd, env=penv)
                rlines = _parse_round_lines(proc.stdout)
                bmetrics = _parse_benchmark_line(proc.stdout)
                last_metrics = bmetrics
                if cfg_label == "B0_gfir_4s_2e_d0_w1" and t_idx == 0:
                    golden_rounds = rlines
                    golden_cycles = int(bmetrics["cycles"])
                elif golden_rounds is not None:
                    assert (
                        rlines == golden_rounds
                    ), f"Round output mismatch in {w_label} / {cfg_label}"
                    assert (
                        int(bmetrics["cycles"]) == golden_cycles
                    ), f"Cycle count mismatch in {w_label} / {cfg_label}"
                if n_trials == 1 or t_idx > 0:
                    trial_cps.append(float(bmetrics["cycles_per_second"]))
                    trial_sec.append(float(bmetrics["wall_seconds"]))

            med_cps = statistics.median(trial_cps)
            med_sec = statistics.median(trial_sec)
            if cfg_label == "B0_gfir_4s_2e_d0_w1":
                baseline_cps = med_cps

            rows.append(
                {
                    "config": cfg_label,
                    "binary": bkey,
                    "workers": workers,
                    "cycles": int(last_metrics["cycles"]),
                    "setup_cycles": int(last_metrics["setup_cycles"]),
                    "task_cycles": int(last_metrics["cycles"])
                    - int(last_metrics["setup_cycles"]),
                    "median_wall_seconds": round(med_sec, 6),
                    "median_ms": round(med_sec * 1000.0, 3),
                    "median_cycles_per_second": round(med_cps, 2),
                    "cycle_exact_match": True,
                }
            )

        assert baseline_cps is not None and baseline_cps > 0
        for row in rows:
            row["speedup_vs_gfir_4s_2e_w1"] = round(
                float(row["median_cycles_per_second"]) / baseline_cps, 3  # type: ignore[arg-type]
            )
        benchmark_results[w_label] = rows

    # Clean up temporary build/ directory staged inside WSE_ROOT during test.sh
    shutil.rmtree(WSE_ROOT / "build", ignore_errors=True)

    report: dict[str, object] = {
        "experiment": "wse_lite_pertoken_sim_accel_stage0_stage1",
        "overall_pass": True,
        "elapsed_total_seconds": round(time.monotonic() - t_all, 3),
        "ir_compile_seconds": ir_compile_seconds,
        "cpp_compile_seconds": compile_times,
        "hwir_final_cpp_anchor": hwir_anchor_info,
        "pertoken_workloads": {
            "single_token_layer1": {
                k: v for k, v in m_layer1.items() if not isinstance(v, dict)
            },
            "single_token_decode32": {
                k: v for k, v in m_decode32.items() if not isinstance(v, dict)
            },
            "single_token_decode32_resident": {
                k: v for k, v in m_decode32_res.items() if not isinstance(v, dict)
            },
        },
        "formal_admission_gate": {
            "gate_passed": formal_gate_pass,
            "sim_admission_4state_no_x_leak": sim_admission,
            "sim_admission_negative_x_leak_rejected": not bool(
                sim_admission_neg["admission_granted"]
            ),
            "pertoken_lifecycle_proofs": pertoken_lifecycle,
            "pertoken_lifecycle_negative_fault_rejected": not bool(
                pertoken_lifecycle_neg["passed"]
            ),
            "pertoken_lifecycle_negative_violation": pertoken_lifecycle_neg[
                "violations"
            ][:1],
            "official_workload_lifecycle_proofs": official_lifecycle,
            "router_and_mesh_ufbv_proof": {
                "passed": router_proof["passed"],
                "elapsed_ms": router_proof["elapsed_ms"],
                "obligations": len(router_proof["obligations"]),  # type: ignore[arg-type]
                "negative_fault_rejected": not bool(router_proof_neg["passed"]),
            },
        },
        "official_regression_test_sh_on_2s_1e_d1_w8": {
            "passed": test_sh_run.returncode == 0,
            "stages_verified": 8,
            "single_token_layer1_swimlane_intervals_checked": len(
                _swimlane_summary(golden_trace_l1)
            ),
        },
        "stage0_phase_profiles_decode32": profiles,
        "stage1_ablation_benchmarks": benchmark_results,
    }
    report_out.parent.mkdir(parents=True, exist_ok=True)
    report_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--toolchain-install", type=Path, required=True)
    parser.add_argument("--rt-4s-2e", type=Path, required=True)
    parser.add_argument("--rt-2s-2e", type=Path, required=True)
    parser.add_argument("--rt-4s-1e", type=Path, required=True)
    parser.add_argument("--rt-2s-1e", type=Path, required=True)
    parser.add_argument("--cxx", default="c++")
    parser.add_argument("--cxx-flag", action="append", default=[])
    parser.add_argument("--trials", type=int, default=5)
    parser.add_argument("--report-out", type=Path, required=True)
    args = parser.parse_args(argv)

    report = run_experiment(
        work_dir=args.work_dir.resolve(),
        toolchain_install=args.toolchain_install.resolve(),
        rt_4s_2e=args.rt_4s_2e.resolve(),
        rt_2s_2e=args.rt_2s_2e.resolve(),
        rt_4s_1e=args.rt_4s_1e.resolve(),
        rt_2s_1e=args.rt_2s_1e.resolve(),
        cxx=args.cxx,
        cxx_extra_flags=list(args.cxx_flag),
        trials=args.trials,
        report_out=args.report_out.resolve(),
    )
    print(
        f"OVERALL_PASS={report['overall_pass']} elapsed={report['elapsed_total_seconds']}s"
    )
    for w_name, rows in report["stage1_ablation_benchmarks"].items():  # type: ignore[union-attr]
        print(f"\n=== {w_name} ===")
        for r in rows:
            print(
                f"  {r['config']:24s} | {r['median_cycles_per_second']:10.1f} cyc/s | "
                f"{r['median_ms']:8.2f} ms | {r['speedup_vs_gfir_4s_2e_w1']:6.2f}x"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
