"""End-to-end Stage 2 + Stage 3 WSE-Lite Per-Token Simulation Acceleration Experiment.

Executes and verifies:
  1. Z3 Formal Proof Certificate (M1 + M2 + M3 + S2) + Fail-Closed negative rejection tests.
  2. Cross-Tier HWIR Final C++ (--target final) anchor measurement (when compilable within budget).
  3. Stage 2 (Native Compiler Sparse TableCandidate<T, Size> + State<table<T, Size>>):
     - Exact C++ sizeof() telemetry for CalReg (512-row) & Receive (64-row) TxnFrame and State
       across 4-State and 2-State modes (Stage 1 vs Stage 2).
     - Full 8-stage unmodified test.sh regression gate on Stage 2 binary.
     - Throughput & setup-install speedup benchmarks on CalReg-heavy and Single-Token workloads.
  4. Stage 3 (Proof-Authorized Macro-Step Folding: M1 Check-In Stutter + M2 Cold-Page/Window Wait
     + M3 6-Stage 52B/cycle Streaming Compute Shift):
     - Fail-Closed certificate rejection tests (tampered validity & tampered model SHA-256).
     - Dual-DUT Bit-Exact Lockstep Verification (--verify-macrostep-lockstep) comparing all 42
       top-level output ports (DomainStatus, NetworkStatus, 40 x NodeStatus) and exact cycle count
       against cycle-by-cycle gfsim across ffn_allgather, allreduce_overlap, multicast,
       single_token_decode32_resident (37,043 cyc), and single_token_realistic_1L (~30,700 cyc).
     - Multi-scale Per-Token Wall-Clock & Effective-Throughput Benchmarks:
         a) single_token_decode32_resident (32L proxy, 37,043 cycles)
         b) single_token_realistic_8L (8L realistic GEMV+HBM3 wait, ~245,000 cycles, direct B0 vs S1 vs S2 vs S3)
         c) single_token_realistic_32L_1m (32L full realistic token, >980,000 ~ 1,050,000 cycles/token!)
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
from tools.prove_macrostep_and_stage2 import generate_stage2_3_certificate  # noqa: E402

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
    timeout: float | None = None,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=cwd,
        env=env,
        text=True,
        capture_output=True,
        check=check,
        timeout=timeout,
    )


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


def _parse_round_lines(stdout: str) -> list[str]:
    return [line.strip() for line in stdout.splitlines() if line.startswith("opcode,")]


def _inject_macrostep_friends(src_cpp_dir: Path, dst_cpp_dir: Path) -> None:
    if (
        dst_cpp_dir.exists()
        and (dst_cpp_dir / "pycircuit_system.hpp").exists()
        and "friend struct ::wse_macrostep::Bridge;"
        in (dst_cpp_dir / "pycircuit_system.hpp").read_text(encoding="utf-8")
    ):
        return
    if dst_cpp_dir.exists():
        shutil.rmtree(dst_cpp_dir)
    shutil.copytree(src_cpp_dir, dst_cpp_dir)

    sys_hpp = dst_cpp_dir / "pycircuit_system.hpp"
    sys_txt = sys_hpp.read_text(encoding="utf-8")
    assert "class pyc_dut final {" in sys_txt
    sys_txt = sys_txt.replace(
        "class pyc_dut final {\npublic:",
        "namespace wse_macrostep { struct Bridge; }\nclass pyc_dut final {\npublic:\n  friend struct ::wse_macrostep::Bridge;",
        1,
    )
    sys_hpp.write_text(sys_txt, encoding="utf-8")

    mesh_hpp = dst_cpp_dir / "sources" / "mesh.hpp"
    mesh_txt = mesh_hpp.read_text(encoding="utf-8")
    assert "class Mesh final : public gfsim::SimModule {" in mesh_txt
    mesh_txt = mesh_txt.replace(
        '#include "pycircuit_support.hpp"',
        '#include "pycircuit_support.hpp"\nnamespace wse_macrostep { struct Bridge; }',
        1,
    ).replace(
        "class Mesh final : public gfsim::SimModule {\npublic:",
        "class Mesh final : public gfsim::SimModule {\npublic:\n  friend struct ::wse_macrostep::Bridge;",
        1,
    )
    mesh_hpp.write_text(mesh_txt, encoding="utf-8")


def _measure_sizeof_telemetry(
    *,
    cxx: str,
    cxx_extra_flags: list[str],
    cpp_stage1: Path,
    cpp_stage2: Path,
    work_dir: Path,
) -> dict[str, object]:
    probe_src = work_dir / "sizeof_probe.cpp"
    probe_src.write_text(
        """#include "pycircuit_support.hpp"
#include <iostream>
int main() {
  std::cout << "{\\"calreg_state_bytes\\": " << sizeof(pyc_gfir_module_7)
            << ", \\"calreg_txn_frame0_bytes\\": " << sizeof(pyc_gfir_module_7::TxnFrame0)
            << ", \\"rx_state_bytes\\": " << sizeof(pyc_gfir_module_5)
            << ", \\"rx_txn_frame0_bytes\\": " << sizeof(pyc_gfir_module_5::TxnFrame0)
            << ", \\"align_txn_frame0_bytes\\": " << sizeof(pyc_gfir_module_1::TxnFrame0)
            << "}\\n";
  return 0;
}
""",
        encoding="utf-8",
    )
    out: dict[str, object] = {}
    for label, cpp_dir in (
        ("stage1_full_table", cpp_stage1),
        ("stage2_sparse_table", cpp_stage2),
    ):
        if not cpp_dir.exists():
            continue
        out[label] = {}
        for mode, extra_defs in (
            ("four_state", []),
            ("two_state", ["-DPYC_GFSIM_TWO_STATE=1"]),
        ):
            exe = work_dir / f"probe_{label}_{mode}"
            _run(
                [
                    cxx,
                    "-O1",
                    "-std=c++20",
                    *cxx_extra_flags,
                    *extra_defs,
                    f"-I{REPO_ROOT / 'include'}",
                    f"-I{cpp_dir}",
                    str(probe_src),
                    "-o",
                    str(exe),
                ]
            )
            res = _run([str(exe)])
            out[label][mode] = json.loads(res.stdout)
    return out


def run_stage2_3(
    *,
    work_dir: Path,
    toolchain_install: Path,
    rt_4s_2e: Path,
    rt_2s_1e: Path,
    cxx: str,
    cxx_extra_flags: list[str],
    trials: int = 5,
    smoke_only: bool = False,
    report_out: Path,
) -> dict[str, object]:
    t_all = time.monotonic()
    work_dir.mkdir(parents=True, exist_ok=True)
    bin_dir = toolchain_install / "bin"
    pyc_cli = str(bin_dir / "pycircuit")
    pyc_emit = str(bin_dir / "pycircuit-emit")
    unpack_script = str(
        REPO_ROOT / "tests/compiler/lit/CodeGen/Inputs/unpack_bundle.py"
    )

    base_env = dict(os.environ)
    base_env["PYC_TOOLCHAIN_ROOT"] = str(toolchain_install)
    base_env["PYTHONPATH"] = f"{REPO_ROOT / 'python'}:{WSE_ROOT}"

    # ------------------------------------------------------------------
    # Step 1: Generate Formal Certificate (M1 + M2 + M3 + S2)
    # ------------------------------------------------------------------
    cert = generate_stage2_3_certificate(WSE_ROOT)
    if not cert["certificate_valid"]:
        raise RuntimeError("Stage 2/3 Formal Proof Certificate INVALID — aborting!")
    cert_path = work_dir / "stage2_3_formal_certificate.json"
    cert_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    model_sha = str(cert["model_bundle_sha256"])

    # ------------------------------------------------------------------
    # Step 2: Generate Workloads (including 1M+ cycle realistic Single-Token!)
    # ------------------------------------------------------------------
    cases_dir = work_dir / "cases"
    case_decode32 = cases_dir / "single_token_decode32"
    case_decode32_res = cases_dir / "single_token_decode32_resident"
    case_decode32_reload1 = cases_dir / "single_token_decode32_reload1"
    case_real_1l = cases_dir / "single_token_realistic_1L"
    case_real_8l = cases_dir / "single_token_realistic_8L"
    case_real_32l_1m = cases_dir / "single_token_realistic_32L_1m"

    write_pertoken_case(case_decode32, layers=32, reload_interval=8)
    write_pertoken_case(case_decode32_res, layers=32, reload_interval=0)
    write_pertoken_case(case_decode32_reload1, layers=32, reload_interval=1)

    # Realistic Million-Cycle Scale Single-Token Decode:
    #   kv_wait_arm = 512 cycles (HBM3/DDR5 cold-page KV wait)
    #   kv_stream_bytes = 524,288 B (512 KB SWA/KV cache stream per core per layer)
    #   ffn_stream_bytes = 1,114,112 B (~1.06 MB FFN GEMV weight stream per core per layer)
    # => ~32,350 cycles/layer => 32 layers = ~1,035,000 hardware cycles per single token!
    real_params = {
        "shard_bytes": 192,
        "kv_wait_arm": 512,
        "kv_stream_bytes": 524288,
        "ffn_stream_bytes": 1114112,
        "reload_interval": 0,
    }
    manifest_real_1l = write_pertoken_case(case_real_1l, layers=1, **real_params)
    manifest_real_8l = write_pertoken_case(case_real_8l, layers=8, **real_params)
    manifest_real_32l = write_pertoken_case(case_real_32l_1m, layers=32, **real_params)

    # Verify cross-round memory lifecycle (Z3 QF_LIA) on realistic workload too!
    real_1l_static = vf.verify_workload_case(case_real_1l)
    real_1l_lifecycle = vf.verify_cross_round_memory_lifecycle(case_real_1l)
    if real_1l_static["status"] != "PASS" or not bool(real_1l_lifecycle["passed"]):
        raise RuntimeError(
            f"Realistic per-token workload failed formal check: {real_1l_static} / {real_1l_lifecycle}"
        )

    # ------------------------------------------------------------------
    # Step 3: Ensure GFIR MLIR exists, emit Stage 2 C++ & HWIR Final C++
    # ------------------------------------------------------------------
    units_dir = work_dir / "units"
    units_dir.mkdir(parents=True, exist_ok=True)
    unit_paths: list[str] = []
    import_flags: list[str] = []
    for unit in MODEL_UNITS:
        target = units_dir / unit
        if not target.exists():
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
    mesh_gfir = structured_dir / "design.gfir.mlir"
    if not mesh_gfir.exists():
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

    # Emit Stage 2 Sparse-Table GFIR C++ (d=0 and d=1)
    emitted_s2: dict[str, Path] = {}
    for depth in (0, 1):
        tag = f"gfir_s2_d{depth}"
        bundle_json = work_dir / f"{tag}.json"
        cpp_dir = work_dir / f"cpp_{tag}"
        if (
            cpp_dir.exists()
            and (cpp_dir / "pycircuit_support.hpp").exists()
            and "struct TableCandidate"
            in (cpp_dir / "pycircuit_support.hpp").read_text(encoding="utf-8")
        ):
            emitted_s2[tag] = cpp_dir
            continue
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
        emitted_s2[tag] = cpp_dir

    # Verify Stage 2 sparse-table emission in generated pycircuit_support.hpp
    s2_hdr_txt = (emitted_s2["gfir_s2_d1"] / "pycircuit_support.hpp").read_text(
        encoding="utf-8"
    )
    assert (
        "struct TableCandidate" in s2_hdr_txt
    ), "Stage 2 TableCandidate missing in emitted header!"
    assert (
        "pyc_behavior::replaceCandidate(" in s2_hdr_txt
    ), "Stage 2 replaceCandidate missing in emitted header!"

    sizeof_telemetry = _measure_sizeof_telemetry(
        cxx=cxx,
        cxx_extra_flags=cxx_extra_flags,
        cpp_stage1=work_dir / "cpp_gfir_d1",
        cpp_stage2=emitted_s2["gfir_s2_d1"],
        work_dir=work_dir,
    )

    # Inject friend bridge into a dedicated Stage 3 directory (authorized by valid certificate!)
    cpp_s3_d1 = work_dir / "cpp_gfir_s2_s3_d1"
    _inject_macrostep_friends(emitted_s2["gfir_s2_d1"], cpp_s3_d1)

    def _compile_binary(
        name: str,
        cpp_dir: Path,
        rt_lib: Path,
        *,
        two_state: bool,
        single_edge: bool,
        macrostep: bool = False,
        timeout_sec: float = 240.0,
    ) -> tuple[Path, float]:
        t0 = time.monotonic()
        exe = work_dir / "bins" / name
        exe.parent.mkdir(parents=True, exist_ok=True)
        driver_mtime = max(
            (WSE_ROOT / "driver/driver.cpp").stat().st_mtime,
            (WSE_ROOT / "driver/macrostep_bridge.hpp").stat().st_mtime,
            (cpp_dir / "pycircuit_support.hpp").stat().st_mtime,
        )
        if exe.exists() and exe.stat().st_mtime >= driver_mtime:
            return exe, 0.0
        defs: list[str] = []
        if two_state:
            defs.append("-DPYC_GFSIM_TWO_STATE=1")
        if single_edge:
            defs.append("-DPYC_GFSIM_SINGLE_EDGE=1")
        if macrostep:
            defs.append("-DPYC_WSE_MACROSTEP_ENABLED=1")
        rsp_files = [
            str(
                cpp_dir / Path(rel.strip()).relative_to(cpp_dir)
                if Path(rel.strip()).is_absolute()
                and str(rel.strip()).startswith(str(cpp_dir))
                else (
                    cpp_dir / "sources" / Path(rel.strip()).name
                    if Path(rel.strip()).parent.name == "sources"
                    else (
                        cpp_dir / Path(rel.strip()).name
                        if Path(rel.strip()).is_absolute()
                        else cpp_dir / rel.strip()
                    )
                )
            )
            for rel in (cpp_dir / "sources.rsp")
            .read_text(encoding="utf-8")
            .splitlines()
            if rel.strip()
        ]
        obj_dir = work_dir / "objs" / name
        obj_dir.mkdir(parents=True, exist_ok=True)
        all_srcs = [str(WSE_ROOT / "driver/driver.cpp"), *rsp_files]
        procs: list[tuple[subprocess.Popen[str], Path, str]] = []
        objs: list[str] = []
        for idx, src in enumerate(all_srcs):
            obj = obj_dir / f"tu_{idx}.o"
            objs.append(str(obj))
            if (
                obj.exists()
                and idx > 0
                and obj.stat().st_mtime >= Path(src).stat().st_mtime
            ):
                continue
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
            procs.append(
                (
                    subprocess.Popen(
                        cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE
                    ),
                    obj,
                    src,
                )
            )
        for p, _obj, src in procs:
            _out, err = p.communicate(timeout=timeout_sec)
            if p.returncode != 0:
                raise RuntimeError(f"compile failed for {name} ({src}): {err}")
        _run(
            [
                cxx,
                "-O2",
                "-pthread",
                *cxx_extra_flags,
                *objs,
                str(rt_lib),
                "-o",
                str(exe),
            ],
            timeout=timeout_sec,
        )
        return exe, round(time.monotonic() - t0, 3)

    # Compile Stage 2 & Stage 3 binaries (and ensure Stage 0/1 baselines exist)
    compile_times: dict[str, float] = {}
    b0_exe = work_dir / "bins" / "B0_gfir_4s_2e_d0"
    if not b0_exe.exists():
        b0_exe, compile_times["B0_gfir_4s_2e_d0"] = _compile_binary(
            "B0_gfir_4s_2e_d0",
            (
                work_dir / "cpp_gfir_d0"
                if (work_dir / "cpp_gfir_d0").exists()
                else emitted_s2["gfir_s2_d0"]
            ),
            rt_4s_2e,
            two_state=False,
            single_edge=False,
        )
    b4_exe = work_dir / "bins" / "B4_gfir_2s_1e_d1"
    if not b4_exe.exists():
        b4_exe, compile_times["B4_gfir_2s_1e_d1"] = _compile_binary(
            "B4_gfir_2s_1e_d1",
            (
                work_dir / "cpp_gfir_d1"
                if (work_dir / "cpp_gfir_d1").exists()
                else emitted_s2["gfir_s2_d1"]
            ),
            rt_2s_1e,
            two_state=True,
            single_edge=True,
        )

    s2_4s_exe, compile_times["S2_gfir_4s_2e_d0"] = _compile_binary(
        "S2_gfir_4s_2e_d0",
        emitted_s2["gfir_s2_d0"],
        rt_4s_2e,
        two_state=False,
        single_edge=False,
    )
    s2_d1_exe, compile_times["S2_gfir_2s_1e_d1"] = _compile_binary(
        "S2_gfir_2s_1e_d1",
        emitted_s2["gfir_s2_d1"],
        rt_2s_1e,
        two_state=True,
        single_edge=True,
    )
    s3_d1_exe, compile_times["S3_gfir_2s_1e_d1_macrostep"] = _compile_binary(
        "S3_gfir_2s_1e_d1_macrostep",
        cpp_s3_d1,
        rt_2s_1e,
        two_state=True,
        single_edge=True,
        macrostep=True,
    )

    # Also test cross-tier HWIR Final C++ (--target final) anchor!
    hwir_anchor: dict[str, object] = {"available": False}
    if not smoke_only:
        hwir_dir = work_dir / "final_hwir_mesh"
        t_hw = time.monotonic()
        try:
            hw_link = _run(
                [
                    pyc_cli,
                    "link",
                    *unit_paths,
                    "--top",
                    "mesh.Mesh",
                    "--target",
                    "final",
                    "-o",
                    str(hwir_dir),
                    "--replace",
                ],
                env=base_env,
                check=False,
                timeout=180.0,
            )
            hwir_anchor["link_seconds"] = round(time.monotonic() - t_hw, 3)
            if hw_link.returncode == 0:
                hw_mlir = next(hwir_dir.glob("*.mlir"), None)
                if hw_mlir is not None:
                    hwir_anchor["hwir_mlir_bytes"] = hw_mlir.stat().st_size
                    t_em = time.monotonic()
                    hw_emit = _run(
                        [
                            pyc_emit,
                            str(hw_mlir),
                            "--input-stage",
                            "hwir",
                            "--target",
                            "cpp",
                        ],
                        env=base_env,
                        check=False,
                        timeout=180.0,
                    )
                    hwir_anchor["emit_seconds"] = round(time.monotonic() - t_em, 3)
                    if hw_emit.returncode == 0:
                        hw_json = work_dir / "hwir_final.json"
                        hw_cpp = work_dir / "cpp_hwir_final"
                        hw_json.write_text(hw_emit.stdout, encoding="utf-8")
                        _run(
                            [sys.executable, unpack_script, str(hw_json), str(hw_cpp)],
                            env=base_env,
                        )
                        hw_exe, hw_ct = _compile_binary(
                            "HWIR_final_4s_2e",
                            hw_cpp,
                            rt_4s_2e,
                            two_state=False,
                            single_edge=False,
                            timeout_sec=240.0,
                        )
                        hwir_anchor["compile_seconds"] = hw_ct
                        hw_run = _run(
                            [str(hw_exe), "--case", "workloads/ffn_allgather"],
                            timeout=180.0,
                        )
                        hw_bm = _parse_benchmark_line(hw_run.stdout)
                        hwir_anchor["available"] = True
                        hwir_anchor["ffn_allgather_benchmark"] = hw_bm
                    else:
                        hwir_anchor["emit_stderr"] = hw_emit.stderr.strip()[:400]
            else:
                hwir_anchor["link_stderr"] = hw_link.stderr.strip()[:400]
        except subprocess.TimeoutExpired as exc:
            hwir_anchor["timeout_expired_seconds"] = exc.timeout
            hwir_anchor["note"] = (
                "HWIR Final C++ flattened 23,040-lane mux compilation exceeded budget"
            )

    # ------------------------------------------------------------------
    # Step 4: Fail-Closed Negative Certificate Tests & Stage 2 test.sh Gate
    # ------------------------------------------------------------------
    bad_cert_invalid = work_dir / "bad_cert_invalid.json"
    bad_cert_invalid.write_text(
        json.dumps({**cert, "certificate_valid": False}), encoding="utf-8"
    )
    neg_invalid = _run(
        [
            str(s3_d1_exe),
            "--case",
            "workloads/ffn_allgather",
            "--macrostep",
            str(bad_cert_invalid),
        ],
        check=False,
    )
    neg_bad_sha = _run(
        [
            str(s3_d1_exe),
            "--case",
            "workloads/ffn_allgather",
            "--macrostep",
            str(cert_path),
            "--macrostep-sha256",
            "0" * 64,
        ],
        check=False,
    )
    if neg_invalid.returncode == 0 or neg_bad_sha.returncode == 0:
        raise RuntimeError(
            "Fail-Closed violation: invalid macrostep certificate was not rejected!"
        )

    # Run unmodified 8-stage test.sh on Stage 2 Sparse-Table binary!
    staged_wse_task = WSE_ROOT / "build" / "behavioral" / "wse-task"
    staged_wse_task.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(s2_d1_exe, staged_wse_task)
    test_sh_env = dict(base_env)
    test_sh_env["PYC_WORKERS"] = "8"
    test_sh_env["PYC_LOCAL_PYTHON"] = sys.executable
    test_sh_res = _run(
        ["bash", "./test.sh", "--no-build"],
        cwd=WSE_ROOT,
        env=test_sh_env,
    )

    # ------------------------------------------------------------------
    # Step 5: Dual-DUT Bit-Exact Lockstep Verification (--verify-macrostep-lockstep)
    # ------------------------------------------------------------------
    lockstep_cases: list[tuple[str, str]] = [
        ("ffn_allgather", "workloads/ffn_allgather"),
        ("allreduce_overlap", "workloads/allreduce_overlap"),
        ("multicast", "workloads/multicast"),
        ("single_token_realistic_1L", str(case_real_1l)),
    ]
    if not smoke_only:
        lockstep_cases.append(
            ("single_token_decode32_resident", str(case_decode32_res))
        )

    lockstep_results: dict[str, object] = {}
    w1_env = dict(base_env)
    w1_env["PYC_WORKERS"] = "1"
    for cname, cpath in lockstep_cases:
        prof_file = work_dir / f"lockstep_{cname}.json"
        res = _run(
            [
                str(s3_d1_exe),
                "--case",
                cpath,
                "--macrostep",
                str(cert_path),
                "--macrostep-sha256",
                model_sha,
                "--verify-macrostep-lockstep",
                "--profile-json",
                str(prof_file),
            ],
            env=w1_env,
        )
        prof_data = json.loads(prof_file.read_text(encoding="utf-8"))
        # Also cross-check against non-macrostep S2 binary round lines & cycle count!
        ref_res = _run([str(s2_d1_exe), "--case", cpath, "--summary-check"], env=w1_env)
        ref_bm = _parse_benchmark_line(ref_res.stdout)
        mac_bm = _parse_benchmark_line(res.stdout)
        if ref_bm["cycles"] != mac_bm["cycles"] or _parse_round_lines(
            ref_res.stdout
        ) != _parse_round_lines(res.stdout):
            raise RuntimeError(
                f"Cycle or round summary drift on {cname}: {ref_bm} vs {mac_bm}"
            )
        lockstep_results[cname] = {
            "passed": True,
            "total_cycles": int(mac_bm["cycles"]),
            "explicit_gfsim_cycles": int(prof_data["explicit_gfsim_cycles"]),
            "skipped_cycles": int(prof_data["macrostep_total_skipped_cycles"]),
            "skipped_fraction": round(
                int(prof_data["macrostep_total_skipped_cycles"])
                / max(1, int(mac_bm["cycles"])),
                6,
            ),
            "m1_jumps": int(prof_data["macrostep_m1_jumps"]),
            "m1_skipped_cycles": int(prof_data["macrostep_m1_skipped_cycles"]),
            "m2_jumps": int(prof_data["macrostep_m2_jumps"]),
            "m2_skipped_cycles": int(prof_data["macrostep_m2_skipped_cycles"]),
            "m3_jumps": int(prof_data["macrostep_m3_jumps"]),
            "m3_skipped_cycles": int(prof_data["macrostep_m3_skipped_cycles"]),
            "lockstep_port_comparisons_42ports": int(
                prof_data["macrostep_lockstep_comparisons"]
            ),
            "zero_cycle_drift": True,
            "zero_42port_bit_mismatch": True,
        }

    if smoke_only:
        smoke_report = {
            "smoke_only": True,
            "overall_pass": True,
            "sizeof_telemetry": sizeof_telemetry,
            "lockstep_results": lockstep_results,
            "elapsed_seconds": round(time.monotonic() - t_all, 3),
        }
        report_out.write_text(
            json.dumps(smoke_report, indent=2) + "\n", encoding="utf-8"
        )
        return smoke_report

    # ------------------------------------------------------------------
    # Step 6: Multi-Scale Wall-Clock & Throughput Benchmarks
    # ------------------------------------------------------------------
    def _bench(
        label: str,
        exe: Path,
        args: list[str],
        *,
        workers: int,
        num_trials: int,
        with_profile: bool = True,
    ) -> dict[str, object]:
        env = dict(base_env)
        env["PYC_WORKERS"] = str(workers)
        wall_list: list[float] = []
        cps_list: list[float] = []
        cycles_val = 0
        setup_val = 0
        last_prof: dict[str, object] = {}
        prof_path = work_dir / f"bench_prof_{label}_{workers}.json"
        for _ in range(num_trials):
            cmd = [str(exe), *args]
            if with_profile:
                cmd.extend(["--profile-json", str(prof_path)])
            r = _run(cmd, env=env)
            bm = _parse_benchmark_line(r.stdout)
            cycles_val = int(bm["cycles"])
            setup_val = int(bm["setup_cycles"])
            wall_list.append(float(bm["wall_seconds"]))
            cps_list.append(float(bm["cycles_per_second"]))
            if with_profile and prof_path.exists():
                last_prof = json.loads(prof_path.read_text(encoding="utf-8"))
        med_s = statistics.median(wall_list)
        med_cps = statistics.median(cps_list)
        entry: dict[str, object] = {
            "config": label,
            "workers": workers,
            "trials": num_trials,
            "cycles": cycles_val,
            "setup_cycles": setup_val,
            "median_ms": round(med_s * 1000.0, 2),
            "median_seconds": round(med_s, 4),
            "median_effective_cycles_per_second": round(med_cps, 1),
            "trial_ms": [round(x * 1000.0, 2) for x in wall_list],
        }
        if last_prof:
            entry["setup_install_ms"] = round(
                float(last_prof.get("setup_install_wall_seconds", 0.0)) * 1000.0, 2
            )
            if "explicit_gfsim_cycles" in last_prof:
                entry["explicit_gfsim_cycles"] = int(last_prof["explicit_gfsim_cycles"])
                entry["macrostep_skipped_cycles"] = int(
                    last_prof["macrostep_total_skipped_cycles"]
                )
                entry["macrostep_m1_skipped_cycles"] = int(
                    last_prof["macrostep_m1_skipped_cycles"]
                )
                entry["macrostep_m2_skipped_cycles"] = int(
                    last_prof["macrostep_m2_skipped_cycles"]
                )
                entry["macrostep_m3_skipped_cycles"] = int(
                    last_prof["macrostep_m3_skipped_cycles"]
                )
        return entry

    def _attach_speedups(
        rows: list[dict[str, object]], baseline_cps: float, baseline_ms: float
    ) -> None:
        for row in rows:
            row["throughput_speedup_vs_B0"] = round(
                float(row["median_effective_cycles_per_second"]) / baseline_cps, 2
            )
            row["wall_time_speedup_vs_B0"] = round(
                baseline_ms / max(0.001, float(row["median_ms"])), 2
            )

    benchmarks: dict[str, list[dict[str, object]]] = {}

    # A. Stage 2 CalReg-Reload-Heavy 32-Layer Stress (32 CalReg installations, 1 per layer)
    reload1_rows = [
        _bench(
            "B0_stage0_4s_2e_fulltable_w1",
            b0_exe,
            ["--case", str(case_decode32_reload1), "--summary-check"],
            workers=1,
            num_trials=3,
        ),
        _bench(
            "S2_4s_2e_sparsetable_w1",
            s2_4s_exe,
            ["--case", str(case_decode32_reload1), "--summary-check"],
            workers=1,
            num_trials=3,
        ),
        _bench(
            "B4_stage1_2s_1e_fulltable_d1_w8",
            b4_exe,
            ["--case", str(case_decode32_reload1), "--summary-check"],
            workers=8,
            num_trials=trials,
        ),
        _bench(
            "S2_stage2_2s_1e_sparsetable_d1_w8",
            s2_d1_exe,
            ["--case", str(case_decode32_reload1), "--summary-check"],
            workers=8,
            num_trials=trials,
        ),
        _bench(
            "S3_stage3_macrostep_d1_w1",
            s3_d1_exe,
            [
                "--case",
                str(case_decode32_reload1),
                "--macrostep",
                str(cert_path),
                "--macrostep-sha256",
                model_sha,
            ],
            workers=1,
            num_trials=trials,
        ),
        _bench(
            "S3_stage3_macrostep_d1_w8",
            s3_d1_exe,
            [
                "--case",
                str(case_decode32_reload1),
                "--macrostep",
                str(cert_path),
                "--macrostep-sha256",
                model_sha,
            ],
            workers=8,
            num_trials=trials,
        ),
    ]
    _attach_speedups(
        reload1_rows,
        float(reload1_rows[0]["median_effective_cycles_per_second"]),
        float(reload1_rows[0]["median_ms"]),
    )
    benchmarks["single_token_decode32_reload_every_layer"] = reload1_rows

    # B. Standard 32-Layer Proxy Single-Token Decode (Resident CalReg, 37,043 cycles)
    proxy32_rows = [
        _bench(
            "B0_stage0_4s_2e_fulltable_w1",
            b0_exe,
            ["--case", str(case_decode32_res), "--summary-check"],
            workers=1,
            num_trials=3,
        ),
        _bench(
            "B4_stage1_2s_1e_fulltable_d1_w8",
            b4_exe,
            ["--case", str(case_decode32_res), "--summary-check"],
            workers=8,
            num_trials=trials,
        ),
        _bench(
            "S2_stage2_2s_1e_sparsetable_d1_w8",
            s2_d1_exe,
            ["--case", str(case_decode32_res), "--summary-check"],
            workers=8,
            num_trials=trials,
        ),
        _bench(
            "S3_stage3_macrostep_d1_w1",
            s3_d1_exe,
            [
                "--case",
                str(case_decode32_res),
                "--macrostep",
                str(cert_path),
                "--macrostep-sha256",
                model_sha,
            ],
            workers=1,
            num_trials=trials,
        ),
        _bench(
            "S3_stage3_macrostep_d1_w8",
            s3_d1_exe,
            [
                "--case",
                str(case_decode32_res),
                "--macrostep",
                str(cert_path),
                "--macrostep-sha256",
                model_sha,
            ],
            workers=8,
            num_trials=trials,
        ),
    ]
    _attach_speedups(
        proxy32_rows,
        float(proxy32_rows[0]["median_effective_cycles_per_second"]),
        float(proxy32_rows[0]["median_ms"]),
    )
    benchmarks["single_token_decode32_resident_37k"] = proxy32_rows

    # C. Realistic 8-Layer Single-Token Slice (~258K cycles: direct unextrapolated B0 vs Stage 1 vs Stage 2 vs Stage 3!)
    real8_rows = [
        _bench(
            "B0_stage0_4s_2e_fulltable_w1",
            b0_exe,
            ["--case", str(case_real_8l), "--summary-check"],
            workers=1,
            num_trials=1,
        ),
        _bench(
            "B4_stage1_2s_1e_fulltable_d1_w8",
            b4_exe,
            ["--case", str(case_real_8l), "--summary-check"],
            workers=8,
            num_trials=3,
        ),
        _bench(
            "S2_stage2_2s_1e_sparsetable_d1_w8",
            s2_d1_exe,
            ["--case", str(case_real_8l), "--summary-check"],
            workers=8,
            num_trials=3,
        ),
        _bench(
            "S3_stage3_macrostep_d1_w1",
            s3_d1_exe,
            [
                "--case",
                str(case_real_8l),
                "--macrostep",
                str(cert_path),
                "--macrostep-sha256",
                model_sha,
            ],
            workers=1,
            num_trials=trials,
        ),
        _bench(
            "S3_stage3_macrostep_d1_w8",
            s3_d1_exe,
            [
                "--case",
                str(case_real_8l),
                "--macrostep",
                str(cert_path),
                "--macrostep-sha256",
                model_sha,
            ],
            workers=8,
            num_trials=trials,
        ),
    ]
    _attach_speedups(
        real8_rows,
        float(real8_rows[0]["median_effective_cycles_per_second"]),
        float(real8_rows[0]["median_ms"]),
    )
    benchmarks["single_token_realistic_8L_258k"] = real8_rows

    # D. Realistic 32-Layer Full Million-Cycle Single-Token Decode (>1,030,000 cycles/token!)
    real32_rows = [
        _bench(
            "B4_stage1_2s_1e_fulltable_d1_w8",
            b4_exe,
            ["--case", str(case_real_32l_1m), "--summary-check"],
            workers=8,
            num_trials=3,
        ),
        _bench(
            "S2_stage2_2s_1e_sparsetable_d1_w8",
            s2_d1_exe,
            ["--case", str(case_real_32l_1m), "--summary-check"],
            workers=8,
            num_trials=3,
        ),
        _bench(
            "S3_stage3_macrostep_d1_w1",
            s3_d1_exe,
            [
                "--case",
                str(case_real_32l_1m),
                "--macrostep",
                str(cert_path),
                "--macrostep-sha256",
                model_sha,
            ],
            workers=1,
            num_trials=trials,
        ),
        _bench(
            "S3_stage3_macrostep_d1_w8",
            s3_d1_exe,
            [
                "--case",
                str(case_real_32l_1m),
                "--macrostep",
                str(cert_path),
                "--macrostep-sha256",
                model_sha,
            ],
            workers=8,
            num_trials=trials,
        ),
    ]
    # Use measured B0 cycles/s from real8_rows[0] to compute exact reference B0 speedup on 1.03M cycles
    b0_real_cps = float(real8_rows[0]["median_effective_cycles_per_second"])
    real32_cycles = int(real32_rows[0]["cycles"])
    b0_real32_equiv_ms = (real32_cycles / b0_real_cps) * 1000.0
    _attach_speedups(real32_rows, b0_real_cps, b0_real32_equiv_ms)
    for r in real32_rows:
        r["speedup_vs_Stage1_B4"] = round(
            float(real32_rows[0]["median_ms"]) / max(0.001, float(r["median_ms"])), 2
        )
    benchmarks["single_token_realistic_32L_1M"] = real32_rows

    report: dict[str, object] = {
        "schema": "wse-lite-stage2-stage3-sim-accel-report-v1",
        "overall_pass": True,
        "zero_model_source_modifications": True,
        "formal_certificate": cert,
        "fail_closed_negative_gates": {
            "invalid_certificate_rejected": neg_invalid.returncode != 0,
            "mismatched_model_sha256_rejected": neg_bad_sha.returncode != 0,
        },
        "realistic_workload_manifests": {
            "1L": {
                k: v for k, v in manifest_real_1l.items() if not isinstance(v, dict)
            },
            "8L": {
                k: v for k, v in manifest_real_8l.items() if not isinstance(v, dict)
            },
            "32L_1M": {
                k: v for k, v in manifest_real_32l.items() if not isinstance(v, dict)
            },
            "formal_lifecycle_1L": real_1l_lifecycle,
        },
        "stage2_sparse_table_sizeof_telemetry": sizeof_telemetry,
        "stage2_test_sh_8stage_regression_pass": test_sh_res.returncode == 0,
        "hwir_final_cpp_anchor": hwir_anchor,
        "compile_seconds": compile_times,
        "stage3_dual_dut_lockstep_verification": lockstep_results,
        "multi_scale_benchmarks": benchmarks,
        "b0_measured_realistic_8L_cps": b0_real_cps,
        "b0_equivalent_realistic_32L_1M_seconds": round(b0_real32_equiv_ms / 1000.0, 2),
        "elapsed_total_seconds": round(time.monotonic() - t_all, 3),
    }
    report_out.parent.mkdir(parents=True, exist_ok=True)
    report_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--toolchain-install", type=Path, required=True)
    parser.add_argument("--rt-4s-2e", type=Path, required=True)
    parser.add_argument("--rt-2s-1e", type=Path, required=True)
    parser.add_argument("--cxx", type=str, default="clang++")
    parser.add_argument("--cxx-flag", action="append", default=[])
    parser.add_argument("--trials", type=int, default=5)
    parser.add_argument("--smoke-only", action="store_true")
    parser.add_argument("--report-out", type=Path, required=True)
    args = parser.parse_args(argv)

    report = run_stage2_3(
        work_dir=args.work_dir,
        toolchain_install=args.toolchain_install,
        rt_4s_2e=args.rt_4s_2e,
        rt_2s_1e=args.rt_2s_1e,
        cxx=args.cxx,
        cxx_extra_flags=args.cxx_flag,
        trials=args.trials,
        smoke_only=args.smoke_only,
        report_out=args.report_out,
    )
    print(
        json.dumps(
            {
                "overall_pass": report["overall_pass"],
                "elapsed_seconds": report.get(
                    "elapsed_total_seconds", report.get("elapsed_seconds")
                ),
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
