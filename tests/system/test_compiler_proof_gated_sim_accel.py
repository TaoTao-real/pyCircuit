"""System tests for compiler-native proof-authorized simulation acceleration.

Validates cross-design generalization on a non-WSE SoC Burst-DMA + Barrier Timer
+ 4-Stage ALU Pipeline design (Dual-DUT bit-exact lockstep + StepUpTo speedup),
inductive 2-state verification (`pycircuit-gfir-smt --verify-two-state`), and
Fail-Closed formal rejection of fault-injected non-affine state machines and
4-state X-leaks.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

pytestmark = pytest.mark.system
ROOT = Path(__file__).resolve().parents[2]


SOC_DESIGN_PY = """# ruff: noqa: F823, F841, N802
import pycircuit as ac


@ac.struct
class DmaBeat:
    valid: ac.u1
    addr: ac.u32
    tag: ac.u8


@ac.struct
class DmaConfig:
    start: ac.u1
    src_base: ac.u32
    dst_base: ac.u32
    beats: ac.u32
    stride: ac.u32
    arm_cycles: ac.u32
    event_push: ac.u1
    event_code: ac.u16
    event_pop: ac.u1


@ac.struct
class SoCStatus:
    phase: ac.u2
    tick: ac.u32
    ch0_busy: ac.u1
    ch1_busy: ac.u1
    ch0_out: DmaBeat
    ch1_out: DmaBeat
    event_valid: ac.u1
    event_data: ac.u16
    done: ac.u1


@ac.module
def AluPipeline4(beat_in: DmaBeat, enabled: ac.u1) -> tuple[DmaBeat, ac.u1]:
    s1: DmaBeat = DmaBeat(valid=0, addr=0, tag=0)
    s2: DmaBeat = DmaBeat(valid=0, addr=0, tag=0)
    s3: DmaBeat = DmaBeat(valid=0, addr=0, tag=0)
    s4: DmaBeat = DmaBeat(valid=0, addr=0, tag=0)

    @ac.rule
    def step_pipe() -> None:
        if enabled:
            s4 = s3
            s3 = s2
            s2 = s1
            s1 = beat_in

    busy = beat_in.valid | s1.valid | s2.valid | s3.valid | s4.valid
    return s4, busy


@ac.module
def BurstDma(
    src_base: ac.u32,
    dst_base: ac.u32,
    beats: ac.u32,
    stride: ac.u32,
    tag_seed: ac.u8,
    launch: ac.u1,
    enabled: ac.u1,
) -> tuple[DmaBeat, ac.u1]:
    rem: ac.u32 = 0
    cur_dst: ac.u32 = 0

    active = 1 if rem != 0 and enabled else 0
    issue = DmaBeat(valid=active, addr=cur_dst, tag=tag_seed)
    retired, pipe_busy = AluPipeline4(issue, enabled)

    @ac.rule
    def advance() -> None:
        if launch:
            rem = beats
            cur_dst = dst_base
        elif active != 0:
            rem = rem - 1
            cur_dst = cur_dst + stride

    return retired, 1 if rem != 0 or pipe_busy else 0


@ac.module
def BarrierTimer(
    start: ac.u1,
    arm_cycles: ac.u32,
    work_busy: ac.u1,
) -> tuple[ac.u2, ac.u32, ac.u1, ac.u1]:
    phase: ac.u2 = 0
    tick: ac.u32 = 0
    target_arm: ac.u32 = 0

    launch_pulse = 1 if phase == 1 and (tick + 1) == target_arm else 0
    done = 1 if phase == 3 else 0

    @ac.rule
    def fsm() -> None:
        if phase == 0:
            if start:
                phase = 1
                tick = 0
                target_arm = arm_cycles
        elif phase == 1:
            tick = tick + 1
            if tick == target_arm:
                phase = 2
        elif phase == 2:
            if not work_busy:
                phase = 3
            else:
                tick = tick + 1
        elif phase == 3:
            if not start:
                phase = 0
                tick = 0

    return phase, tick, launch_pulse, done


@ac.module
def SoCTop(cfg: DmaConfig) -> SoCStatus:
    ev_q = ac.queue[ac.u16](
        depth=4,
        latency=1,
        ready_policy="local_occupancy",
        in_valid=cfg.event_push,
        in_data=cfg.event_code,
        out_ready=cfg.event_pop,
    )
    ch0_out, ch0_busy = BurstDma(
        cfg.src_base,
        cfg.dst_base,
        cfg.beats,
        cfg.stride,
        0x5A,
        launch,
        1 if phase == 2 else 0,
    )
    ch1_out, ch1_busy = BurstDma(
        cfg.src_base + 0x10000,
        cfg.dst_base + 0x20000,
        cfg.beats,
        cfg.stride,
        0xA5,
        launch,
        1 if phase == 2 else 0,
    )
    phase, tick, launch, done = BarrierTimer(
        cfg.start, cfg.arm_cycles, ch0_busy | ch1_busy
    )
    return SoCStatus(
        phase=phase,
        tick=tick,
        ch0_busy=ch0_busy,
        ch1_busy=ch1_busy,
        ch0_out=ch0_out,
        ch1_out=ch1_out,
        event_valid=ev_q.valid,
        event_data=ev_q.data,
        done=done,
    )
"""


SOC_DRIVER_CPP = r"""
#include "pycircuit_system.hpp"

#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>

namespace {

using WireCfg = decltype(pyc_dut::Inputs{}.cfg);
using RawCfg = typename WireCfg::value_type;

WireCfg makeCfg(bool start, std::uint32_t src, std::uint32_t dst,
                std::uint32_t beats, std::uint32_t stride,
                std::uint32_t arm, bool evPush = false,
                std::uint16_t evCode = 0, bool evPop = false) {
  RawCfg raw{};
  raw.start = gfsim::Bits<1>{start};
  raw.src_base = gfsim::Bits<32>{src};
  raw.dst_base = gfsim::Bits<32>{dst};
  raw.beats = gfsim::Bits<32>{beats};
  raw.stride = gfsim::Bits<32>{stride};
  raw.arm_cycles = gfsim::Bits<32>{arm};
  raw.event_push = gfsim::Bits<1>{evPush};
  raw.event_code = gfsim::Bits<16>{evCode};
  raw.event_pop = gfsim::Bits<1>{evPop};
  return WireCfg::known(raw);
}

void initDut(pyc_dut &dut) {
  dut.system().Build();
  dut.system().Reset();
}

void driveInputs(pyc_dut &dut, const WireCfg &cfg, bool rst, bool clk = false) {
  pyc_dut::Inputs in{};
  in.cfg = cfg;
  in.pyc_7079635f636c6b = pyc_behavior::level(clk);
  in.pyc_7079635f727374 = pyc_behavior::level(rst);
  dut.drive(in);
}

void stepOneCycle(pyc_dut &dut, const WireCfg &cfg, bool rst = false) {
  driveInputs(dut, cfg, rst, false);
  if (dut.system().Step() != gfsim::SimStepResult::Running) {
    std::cerr << "Low step failed\n";
    std::exit(2);
  }
  driveInputs(dut, cfg, rst, true);
  if (dut.system().Step() != gfsim::SimStepResult::Running) {
    std::cerr << "High step failed\n";
    std::exit(2);
  }
}

void resetDut(pyc_dut &dut, const WireCfg &idle) {
  stepOneCycle(dut, idle, true);
  stepOneCycle(dut, idle, false);
}

bool sameStatus(pyc_dut &a, pyc_dut &b) {
  return pyc_behavior::sameWireValue(a.sample().result, b.sample().result);
}

bool isDone(pyc_dut &dut) {
  const auto &res = dut.sample().result;
  return res.isFullyKnown() && res.value().done.value() != 0;
}

} // namespace

int main() {
  // 1) Dual-DUT bit-exact lockstep across barrier + burst + FIFO + drain.
  pyc_dut ref, fast;
  initDut(ref);
  initDut(fast);
  const auto idle = makeCfg(false, 0, 0, 0, 0, 0);
  resetDut(ref, idle);
  resetDut(fast, idle);
  if (!sameStatus(ref, fast)) {
    std::cerr << "Reset mismatch\n";
    return 1;
  }

  // Launch round 1: arm=250 cycles, beats=1024, stride=64.
  const auto launch1 = makeCfg(true, 0x1000, 0x8000, 1024, 64, 250);
  stepOneCycle(ref, launch1);
  {
    driveInputs(fast, launch1, false);
    auto r = fast.system().StepUpTo(1);
    if (r.completedSamples != 1 || !sameStatus(ref, fast)) {
      std::cerr << "Launch mismatch\n";
      return 1;
    }
  }

  // Drop start=0 and advance until done==1 using StepUpTo(500) vs ref Step().
  const auto runCfg = makeCfg(false, 0x1000, 0x8000, 1024, 64, 250);
  driveInputs(fast, runCfg, false);
  std::size_t totalCycles = 0;
  std::size_t totalFolded = 0;
  std::size_t macroCalls = 0;
  while (totalCycles < 2000) {
    auto win = fast.system().StepUpTo(500);
    if (win.status != gfsim::SimStepResult::Running ||
        win.completedSamples == 0) {
      std::cerr << "StepUpTo failed\n";
      return 1;
    }
    totalFolded += win.previewedCycles;
    ++macroCalls;
    for (std::size_t c = 0; c < win.completedSamples; ++c)
      stepOneCycle(ref, runCfg);
    totalCycles += win.completedSamples;
    if (!sameStatus(ref, fast)) {
      std::cerr << "Lockstep mismatch at cycle " << totalCycles
                << " (last window steps=" << win.completedSamples
                << " folded=" << win.previewedCycles << ")\n";
      return 1;
    }
    if (isDone(fast))
      break;
  }

  if (totalCycles < 1270 || totalFolded < 1200) {
    std::cerr << "Expected macro-folding > 1200 cycles, got total="
              << totalCycles << " folded=" << totalFolded
              << " calls=" << macroCalls << "\n";
    return 1;
  }

  // Exercise FIFO push/pop and verify MaxMacroStep clamps to 1 while non-empty.
  const auto pushCfg = makeCfg(false, 0, 0, 0, 0, 0, true, 0xBEEF, false);
  driveInputs(fast, pushCfg, false);
  {
    auto win = fast.system().StepUpTo(64);
    if (win.completedSamples != 1) {
      std::cerr << "Expected FIFO push to clamp StepUpTo to 1, got "
                << win.completedSamples << "\n";
      return 1;
    }
    stepOneCycle(ref, pushCfg);
    if (!sameStatus(ref, fast))
      return 1;
  }
  driveInputs(fast, idle, false);
  if (fast.system().MaxMacroStep() != 1) {
    std::cerr << "Expected non-empty FIFO to clamp MaxMacroStep to 1, got "
              << fast.system().MaxMacroStep() << "\n";
    return 1;
  }
  const auto popCfg = makeCfg(false, 0, 0, 0, 0, 0, false, 0, true);
  stepOneCycle(ref, popCfg);
  driveInputs(fast, popCfg, false);
  fast.system().StepUpTo(16);
  if (!sameStatus(ref, fast))
    return 1;

  // 2) 100,000-cycle wall-clock benchmark (arm=20,000 + beats=80,000).
  resetDut(ref, idle);
  resetDut(fast, idle);
  const auto benchLaunch = makeCfg(true, 0x4000, 0x9000, 80000, 32, 20000);
  const auto benchRun = makeCfg(false, 0x4000, 0x9000, 80000, 32, 20000);

  auto t0 = std::chrono::steady_clock::now();
  stepOneCycle(ref, benchLaunch);
  std::size_t refCycles = 1;
  while (!isDone(ref)) {
    stepOneCycle(ref, benchRun);
    ++refCycles;
  }
  auto t1 = std::chrono::steady_clock::now();

  auto t2 = std::chrono::steady_clock::now();
  driveInputs(fast, benchLaunch, false);
  fast.system().StepUpTo(1);
  driveInputs(fast, benchRun, false);
  std::size_t fastCycles = 1;
  std::size_t fastFolded = 0;
  std::size_t fastWindows = 1;
  while (!isDone(fast)) {
    auto w = fast.system().StepUpTo(200000);
    fastCycles += w.completedSamples;
    fastFolded += w.previewedCycles;
    ++fastWindows;
  }
  auto t3 = std::chrono::steady_clock::now();

  if (refCycles != fastCycles || !sameStatus(ref, fast)) {
    std::cerr << "100K benchmark parity mismatch: refCycles=" << refCycles
              << " fastCycles=" << fastCycles << "\n";
    return 1;
  }

  double refSec = std::chrono::duration<double>(t1 - t0).count();
  double fastSec = std::chrono::duration<double>(t3 - t2).count();
  double speedup = fastSec > 0.0 ? (refSec / fastSec) : 0.0;
  std::cout << "{\"lockstep_cycles\":" << totalCycles
            << ",\"lockstep_folded\":" << totalFolded
            << ",\"bench_cycles\":" << fastCycles
            << ",\"bench_folded\":" << fastFolded
            << ",\"bench_windows\":" << fastWindows
            << ",\"ref_sec\":" << refSec
            << ",\"fast_sec\":" << fastSec
            << ",\"speedup\":" << speedup << "}\n";
  return 0;
}
"""


FAULT_NON_AFFINE_PY = """# ruff: noqa: F823, F841, N802
import pycircuit as ac


@ac.module
def FaultNonAffine(enable: ac.u1) -> tuple[ac.u32, ac.u16]:
    # Deceptive 2-step counter: from cnt=0 -> 1 -> 2 (looks like +1 for 2 steps!),
    # then at cnt=2 ((cnt & 2) != 0) jumps by +5 to 7! Z3 3-step proof MUST reject.
    cnt: ac.u32 = 0
    lfsr: ac.u16 = 1

    @ac.rule
    def step_bad() -> None:
        if enable:
            cnt = cnt + 5 if (cnt & 2) != 0 else cnt + 1
            lfsr = (lfsr << 1) ^ ((lfsr >> 7) & 1)

    return cnt, lfsr
"""


FAULT_DRIVER_CPP = r"""
#include "pycircuit_system.hpp"
#include <iostream>

int main() {
  pyc_dut ref, fast;
  ref.system().Build();
  ref.system().Reset();
  fast.system().Build();
  fast.system().Reset();
  auto drive = [](pyc_dut &d, bool en, bool rst) {
    pyc_dut::Inputs in{};
    in.enable = pyc_behavior::level(en);
    in.pyc_7079635f636c6b = pyc_behavior::level(false);
    in.pyc_7079635f727374 = pyc_behavior::level(rst);
    d.drive(in);
  };
  auto reset = [&](pyc_dut &d) {
    drive(d, false, true);
    d.system().StepUpTo(1);
    drive(d, false, false);
    d.system().StepUpTo(1);
  };
  reset(ref);
  reset(fast);
  drive(ref, true, false);
  drive(fast, true, false);
  for (int i = 0; i < 32; ++i) {
    if (fast.system().MaxMacroStep() != 1) {
      std::cerr << "SECURITY/SOUNDNESS FAILURE: non-affine counter authorized "
                   "MaxMacroStep=" << fast.system().MaxMacroStep() << "\n";
      return 1;
    }
    ref.system().StepUpTo(1);
    auto w = fast.system().StepUpTo(64);
    if (w.completedSamples != 1 || w.previewedCycles != 0 ||
        !pyc_behavior::sameWireValue(ref.sample().result_0,
                                     fast.sample().result_0) ||
        !pyc_behavior::sameWireValue(ref.sample().result_1,
                                     fast.sample().result_1)) {
      std::cerr << "Fallback lockstep mismatch at cycle " << i << "\n";
      return 1;
    }
  }
  std::cout << "FAULT_NON_AFFINE_FAIL_CLOSED_PASS\n";
  return 0;
}
"""


X_LEAK_PY = """# ruff: noqa: F823, F841, N802
import pycircuit as ac


@ac.module
def XLeakMod(sel: ac.u1, val: ac.u8) -> ac.u8:
    reg: ac.u8 = 0

    @ac.rule
    def leak() -> None:
        if sel:
            reg = ac.four_state("xxxxxxxx")
        else:
            reg = val

    return reg
"""


def _toolchain(tmp_path: Path):
    prefix = os.environ.get("PYC_TOOLCHAIN_ROOT")
    if not prefix:
        pytest.skip("installed compiler/runtime required (set PYC_TOOLCHAIN_ROOT)")
    p = Path(prefix)
    cli = str(p / "bin/pycircuit")
    emitter = str(p / "bin/pycircuit-emit")
    gfir_smt = str(p / "bin/pycircuit-gfir-smt")
    cxx = os.environ.get("CXX") or shutil.which("clang++") or shutil.which("g++")
    z3 = shutil.which("z3")
    assert cxx, "C++20 compiler required"
    assert z3, "z3 required"
    return p, cli, emitter, gfir_smt, cxx, z3


def _run_checked(cmd: list[str], **kwargs) -> subprocess.CompletedProcess[str]:
    res = subprocess.run(cmd, check=False, capture_output=True, text=True, **kwargs)
    assert res.returncode == 0, (
        f"Command {cmd} failed (rc={res.returncode}):\n"
        f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
    )
    return res


def _compile_and_emit(
    work: Path,
    src_name: str,
    src_code: str,
    top_sym: str,
    cli: str,
    emitter: str,
    emit_env: dict[str, str] | None = None,
) -> tuple[Path, dict, Path]:
    src_dir = work / "model"
    src_dir.mkdir(parents=True, exist_ok=True)
    (src_dir / f"{src_name}.py").write_text(src_code)
    unit_out = work / "units" / src_name
    unit_out.parent.mkdir(parents=True, exist_ok=True)
    structured_out = work / "structured"
    _run_checked(
        [
            cli,
            "compile",
            "-c",
            f"{src_name}.py",
            "--source-root",
            str(src_dir),
            "-o",
            str(unit_out),
            "--replace",
        ]
    )
    _run_checked(
        [
            cli,
            "link",
            str(unit_out),
            "--top",
            f"{src_name}.{top_sym}",
            "--target",
            "gfir",
            "-o",
            str(structured_out),
            "--replace",
        ]
    )
    gfir_mlir = structured_out / "design.gfir.mlir"
    res = _run_checked(
        [emitter, str(gfir_mlir), "--input-stage", "gfir", "--target", "cpp"],
        env=emit_env,
    )
    bundle_json = work / "behavioral.json"
    bundle_json.write_text(res.stdout)
    bundle = json.loads(res.stdout)
    cpp_dir = work / "behavioral"
    _run_checked(
        [
            os.environ.get("PYC_LOCAL_PYTHON", "python3"),
            str(ROOT / "tests/compiler/lit/CodeGen/Inputs/unpack_bundle.py"),
            str(bundle_json),
            str(cpp_dir),
        ]
    )
    return gfir_mlir, bundle, cpp_dir


def test_soc_burst_dma_pipeline_macrostep_lockstep_and_speedup(tmp_path: Path):
    prefix, cli, emitter, gfir_smt, cxx, z3 = _toolchain(tmp_path)
    stats_file = tmp_path / "soc_z3_stats.json"
    emit_env = dict(os.environ, PYCIRCUIT_Z3_STATS_OUT=str(stats_file))
    gfir_mlir, bundle, cpp_dir = _compile_and_emit(
        tmp_path / "soc",
        "soc",
        SOC_DESIGN_PY,
        "SoCTop",
        cli,
        emitter,
        emit_env=emit_env,
    )

    # 1) Static & SMT 2-state soundness proof (`--verify-two-state` -> UNSAT).
    assert bundle["needs_four_state"] is False
    smt = subprocess.run(
        [gfir_smt, str(gfir_mlir), "--verify-two-state"],
        check=True,
        capture_output=True,
        text=True,
    )
    z3_two = subprocess.run(
        [z3, "-in"], input=smt.stdout, check=True, capture_output=True, text=True
    )
    assert z3_two.stdout.strip().splitlines()[-1] == "unsat"

    # 2) Compile-time Z3 proof telemetry confirms solver discharge ran cleanly.
    z3_stats = json.loads(stats_file.read_text())
    assert z3_stats["root_module"].endswith("SoCTop")
    assert z3_stats["total_queries"] >= 8

    # 3) Build and run Dual-DUT lockstep + 100K-cycle benchmark driver.
    driver_cpp = tmp_path / "soc" / "driver.cpp"
    driver_cpp.write_text(SOC_DRIVER_CPP)
    exe = tmp_path / "soc" / "soc_bench"
    cmd = cxx.split() + [
        "-O2",
        "-std=c++20",
        "-pthread",
        f"-I{prefix / 'include'}",
        f"-I{cpp_dir}",
        str(driver_cpp),
        f"@{cpp_dir / 'sources.rsp'}",
        str(prefix / "lib/libpyc6_runtime.a"),
        "-o",
        str(exe),
    ]
    subprocess.run(cmd, check=True, capture_output=True, text=True)
    run = subprocess.run([str(exe)], check=True, capture_output=True, text=True)
    metrics = json.loads(run.stdout.strip())
    assert metrics["lockstep_folded"] >= 1200
    assert metrics["bench_cycles"] >= 100000
    assert metrics["bench_folded"] >= 99950
    assert metrics["speedup"] >= 20.0, f"Expected >=20x speedup, got {metrics}"


def test_negative_fault_injected_non_affine_counter_and_two_state_x_leak(
    tmp_path: Path,
):
    prefix, cli, emitter, gfir_smt, cxx, z3 = _toolchain(tmp_path)

    # Part A: Fault-injected 2-step-deceptive non-affine counter + LFSR ->
    # observable runtime contract MUST keep MaxMacroStep() == 1 on every step.
    _, _, fault_cpp = _compile_and_emit(
        tmp_path / "fault",
        "fault_mod",
        FAULT_NON_AFFINE_PY,
        "FaultNonAffine",
        cli,
        emitter,
    )

    driver_cpp = tmp_path / "fault" / "driver.cpp"
    driver_cpp.write_text(FAULT_DRIVER_CPP)
    exe = tmp_path / "fault" / "fault_test"
    cmd = cxx.split() + [
        "-O2",
        "-std=c++20",
        "-pthread",
        f"-I{prefix / 'include'}",
        f"-I{fault_cpp}",
        str(driver_cpp),
        f"@{fault_cpp / 'sources.rsp'}",
        str(prefix / "lib/libpyc6_runtime.a"),
        "-o",
        str(exe),
    ]
    subprocess.run(cmd, check=True, capture_output=True, text=True)
    run = subprocess.run([str(exe)], check=True, capture_output=True, text=True)
    assert "FAULT_NON_AFFINE_FAIL_CLOSED_PASS" in run.stdout

    # Part B: Explicit 4-state X-leak -> needs_four_state == True & --verify-two-state -> SAT.
    x_mlir, x_bundle, _ = _compile_and_emit(
        tmp_path / "xleak", "xleak", X_LEAK_PY, "XLeakMod", cli, emitter
    )
    assert x_bundle["needs_four_state"] is True
    smt = subprocess.run(
        [gfir_smt, str(x_mlir), "--verify-two-state"],
        check=True,
        capture_output=True,
        text=True,
    )
    z3_x = subprocess.run(
        [z3, "-in"], input=smt.stdout, check=True, capture_output=True, text=True
    )
    assert z3_x.stdout.strip().splitlines()[-1] == "sat"


STRUCTURED_MEM_MACRO_PY = """# ruff: noqa: F823, F841, N802
import pycircuit as ac


@ac.struct
class MemCtrl:
    start_timer: ac.u1
    timer_beats: ac.u32
    raddr_base: ac.u4
    stream_addr: ac.u1
    use_sync_out: ac.u1
    ren: ac.u1
    wen: ac.u1
    waddr: ac.u4
    wdata: ac.u16


@ac.struct
class MemStatus:
    rem: ac.u32
    acc: ac.u16
    byte_rdata: ac.u16
    muxed_sync: ac.u16


@ac.module
def MemBurstUnit(ctrl: MemCtrl) -> MemStatus:
    rem: ac.u32 = 0
    cursor: ac.u4 = 0
    acc: ac.u16 = 0

    eff_raddr = cursor if ctrl.stream_addr else ctrl.raddr_base
    bdata = ac.byte_mem[ac.u16](
        eff_raddr,
        ctrl.wen,
        ctrl.waddr,
        ctrl.wdata,
        3,
        depth=16,
    )
    sdata = ac.sync_mem[ac.u16](
        ctrl.ren,
        ctrl.raddr_base,
        ctrl.wen,
        ctrl.waddr,
        ctrl.wdata,
        3,
        depth=16,
    )

    @ac.rule
    def tick() -> None:
        if ctrl.start_timer:
            rem = ctrl.timer_beats
            cursor = ctrl.raddr_base
            acc = 0
        elif rem != 0:
            rem = rem - 1
            if ctrl.stream_addr:
                cursor = cursor + 1
                acc = acc + bdata

    return MemStatus(
        rem=rem,
        acc=acc,
        byte_rdata=bdata,
        muxed_sync=sdata if ctrl.use_sync_out else 0,
    )
"""


STRUCTURED_MEM_DRIVER_CPP = r"""
#include "pycircuit_system.hpp"

#include <cstdint>
#include <cstdlib>
#include <iostream>

namespace {

using WireCtrl = decltype(pyc_dut::Inputs{}.ctrl);
using RawCtrl = typename WireCtrl::value_type;

WireCtrl makeCtrl(bool start, std::uint32_t beats, std::uint8_t raddr,
                  bool streamAddr, bool useSyncOut, bool ren, bool wen,
                  std::uint8_t waddr, std::uint16_t wdata) {
  RawCtrl raw{};
  raw.start_timer = gfsim::Bits<1>{start};
  raw.timer_beats = gfsim::Bits<32>{beats};
  raw.raddr_base = gfsim::Bits<4>{raddr};
  raw.stream_addr = gfsim::Bits<1>{streamAddr};
  raw.use_sync_out = gfsim::Bits<1>{useSyncOut};
  raw.ren = gfsim::Bits<1>{ren};
  raw.wen = gfsim::Bits<1>{wen};
  raw.waddr = gfsim::Bits<4>{waddr};
  raw.wdata = gfsim::Bits<16>{wdata};
  return WireCtrl::known(raw);
}

void drive(pyc_dut &dut, const WireCtrl &ctrl, bool rst, bool clk = false) {
  pyc_dut::Inputs in{};
  in.ctrl = ctrl;
  in.pyc_7079635f636c6b = pyc_behavior::level(clk);
  in.pyc_7079635f727374 = pyc_behavior::level(rst);
  dut.drive(in);
}

void stepCycle(pyc_dut &dut, const WireCtrl &ctrl, bool rst = false) {
  drive(dut, ctrl, rst, false);
  if (dut.system().Step() != gfsim::SimStepResult::Running) std::exit(2);
  drive(dut, ctrl, rst, true);
  if (dut.system().Step() != gfsim::SimStepResult::Running) std::exit(2);
}

void assertSame(pyc_dut &a, pyc_dut &b, const char *ctx) {
  if (!pyc_behavior::sameWireValue(a.sample().result, b.sample().result)) {
    std::cerr << "Mismatch at " << ctx << "\n";
    std::exit(3);
  }
}

} // namespace

int main() {
  pyc_dut ref, fast;
  ref.system().Build();
  ref.system().Reset();
  fast.system().Build();
  fast.system().Reset();

  const auto idle = makeCtrl(false, 0, 0, false, false, false, false, 0, 0);
  stepCycle(ref, idle, true);
  stepCycle(fast, idle, true);

  // 1) Active SRAM write -> MaxMacroStep() MUST fail-closed to 1.
  for (std::uint8_t idx = 0; idx < 4; ++idx) {
    const auto wr = makeCtrl(false, 0, idx, false, false, false, true, idx,
                             static_cast<std::uint16_t>(0x1100u + idx));
    drive(fast, wr, false, false);
    if (fast.system().MaxMacroStep() != 1) {
      std::cerr << "Expected MaxMacroStep()==1 during active write\n";
      return 4;
    }
    stepCycle(ref, wr);
    auto wres = fast.system().StepUpTo(16);
    if (wres.completedSamples != 1 || wres.previewedCycles != 0) return 5;
    assertSame(ref, fast, "active_write");
  }

  // 2) Launch 250-beat timer, then hold wen=0, ren=0, steady raddr=2:
  //    byte_mem read is steady & sync_mem output is muxed off -> folds >= 240 cycles!
  const auto launch = makeCtrl(true, 250, 2, false, false, false, false, 0, 0);
  stepCycle(ref, launch);
  stepCycle(fast, launch);
  assertSame(ref, fast, "post_launch");

  const auto holdSteady = makeCtrl(false, 0, 2, false, false, false, false, 0, 0);
  std::uint64_t foldedSteady = 0;
  std::uint64_t doneSteady = 0;
  while (doneSteady < 255) {
    drive(fast, holdSteady, false, false);
    auto r = fast.system().StepUpTo(255 - doneSteady);
    foldedSteady += r.previewedCycles;
    for (std::size_t i = 0; i < r.completedSamples; ++i)
      stepCycle(ref, holdSteady);
    doneSteady += r.completedSamples;
    assertSame(ref, fast, "steady_fold");
  }
  if (foldedSteady < 240) {
    std::cerr << "Expected >=240 folded cycles on steady byte_mem, got "
              << foldedSteady << "\n";
    return 6;
  }

  // 3) Prime sync_mem steady read at addr=3 (1 cycle), then fold 120 cycles
  //    with ren=1, wen=0, use_sync_out=1, steady raddr=3!
  const auto launchSync = makeCtrl(true, 120, 3, false, true, true, false, 0, 0);
  stepCycle(ref, launchSync);
  stepCycle(fast, launchSync);
  assertSame(ref, fast, "sync_prime");

  const auto holdSync = makeCtrl(false, 0, 3, false, true, true, false, 0, 0);
  std::uint64_t foldedSync = 0;
  std::uint64_t doneSync = 0;
  while (doneSync < 120) {
    drive(fast, holdSync, false, false);
    auto r = fast.system().StepUpTo(120 - doneSync);
    foldedSync += r.previewedCycles;
    for (std::size_t i = 0; i < r.completedSamples; ++i)
      stepCycle(ref, holdSync);
    doneSync += r.completedSamples;
    assertSame(ref, fast, "sync_steady_read");
  }
  if (foldedSync < 110) {
    std::cerr << "Expected >=110 folded cycles on steady sync_mem read, got "
              << foldedSync << "\n";
    return 7;
  }

  // 4) Dynamic streaming raddr (`stream_addr=1`) feeding byte_rdata output ->
  //    MaxMacroStep() MUST clamp to 1 during active streaming!
  const auto launchStream = makeCtrl(true, 12, 0, true, false, false, false, 0, 0);
  stepCycle(ref, launchStream);
  stepCycle(fast, launchStream);
  const auto streamRun = makeCtrl(false, 0, 0, true, false, false, false, 0, 0);
  for (int i = 0; i < 6; ++i) {
    drive(fast, streamRun, false, false);
    if (fast.system().MaxMacroStep() != 1) {
      std::cerr << "Expected MaxMacroStep()==1 during streaming raddr\n";
      return 8;
    }
    auto r = fast.system().StepUpTo(8);
    if (r.completedSamples != 1) return 9;
    stepCycle(ref, streamRun);
    assertSame(ref, fast, "streaming_raddr");
  }

  std::cout << "STRUCTURED_MEM_MACROSTEP_PASS folded_byte=" << foldedSteady
            << " folded_sync=" << foldedSync << "\n";
  return 0;
}
"""


def test_z3_proof_cache_and_structured_memory_macro_stepping(tmp_path: Path):
    prefix, cli, emitter, _, cxx, _ = _toolchain(tmp_path)
    cache_dir = tmp_path / "z3_cache"
    cold_stats_file = tmp_path / "cold_stats.json"
    warm_stats_file = tmp_path / "warm_stats.json"

    cold_env = dict(
        os.environ,
        PYCIRCUIT_Z3_CACHE_DIR=str(cache_dir),
        PYCIRCUIT_Z3_STATS_OUT=str(cold_stats_file),
    )
    gfir_mlir, _, cpp_dir = _compile_and_emit(
        tmp_path / "mem_cold",
        "mem_mod",
        STRUCTURED_MEM_MACRO_PY,
        "MemBurstUnit",
        cli,
        emitter,
        emit_env=cold_env,
    )
    cold_stats = json.loads(cold_stats_file.read_text())
    assert cold_stats["total_queries"] >= 2
    assert cold_stats["process_invocations"] >= 2
    assert cold_stats["disk_cache_hits"] == 0

    # Second emission against the same GFIR with PYCIRCUIT_Z3_CACHE_DIR hits 100% cache.
    warm_env = dict(
        os.environ,
        PYCIRCUIT_Z3_CACHE_DIR=str(cache_dir),
        PYCIRCUIT_Z3_STATS_OUT=str(warm_stats_file),
    )
    warm_res = _run_checked(
        [emitter, str(gfir_mlir), "--input-stage", "gfir", "--target", "cpp"],
        env=warm_env,
    )
    warm_stats = json.loads(warm_stats_file.read_text())
    assert warm_stats["total_queries"] == cold_stats["total_queries"]
    assert warm_stats["disk_cache_hits"] == cold_stats["total_queries"]
    assert warm_stats["process_invocations"] == 0
    assert warm_stats["solver_microseconds"] == 0
    assert warm_res.stdout == (tmp_path / "mem_cold" / "behavioral.json").read_text()

    # Build and run Dual-DUT lockstep driver for embedded byte_mem + sync_mem.
    driver_cpp = tmp_path / "mem_cold" / "driver.cpp"
    driver_cpp.write_text(STRUCTURED_MEM_DRIVER_CPP)
    exe = tmp_path / "mem_cold" / "mem_test"
    cmd = cxx.split() + [
        "-O2",
        "-std=c++20",
        "-pthread",
        f"-I{prefix / 'include'}",
        f"-I{cpp_dir}",
        str(driver_cpp),
        f"@{cpp_dir / 'sources.rsp'}",
        str(prefix / "lib/libpyc6_runtime.a"),
        "-o",
        str(exe),
    ]
    subprocess.run(cmd, check=True, capture_output=True, text=True)
    run = subprocess.run([str(exe)], check=True, capture_output=True, text=True)
    assert "STRUCTURED_MEM_MACROSTEP_PASS" in run.stdout


RUNTIME_PRECHECK_AND_PROBE_CPP = r"""
#include "gfsim/SimSystem.h"
#include "gfsim/sampled_clock.h"

#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>

namespace {

struct Counter final : gfsim::SimModule {
  Counter() : SimModule("counter") {}
  unsigned val = 0, next = 0;
  bool HasWork() const noexcept override { return true; }
  void Work() override { next = val + 1; }
  void Xfer() noexcept override { val = next; }
  void DiscardNext() noexcept override { next = val; }
  std::uint64_t MaxMacroStep() const noexcept override { return 100; }
  void ApplyMacroStep(std::uint64_t dt) noexcept override { next = (val += dt); }
};

struct PrecheckSystem final : gfsim::SimSystem {
  Counter a;
  PrecheckSystem() {
    if (!AddModule(a)) std::exit(10);
    Build();
    Reset();
  }
  bool Precheck() noexcept override { return a.next != 3; }
};

struct ClockedRoot final : gfsim::SimModule {
  explicit ClockedRoot(unsigned forcedPhases = 0)
      : SimModule("clocked_counter"), forcedPhases_(forcedPhases) {}
  bool prev = false, clk = false, updating = false;
  std::uint64_t count = 0;
  unsigned forcedPhases_ = 0;
  bool HasWork() const noexcept override { return true; }
  unsigned PrepareMacroClockPhase(unsigned p) noexcept override {
    const unsigned ph =
        forcedPhases_ != 0 ? forcedPhases_ : (gfsim::singleEdgeSamples ? 1u : 2u);
    clk = (ph == 1u) || (p != 0);
    return ph;
  }
  void Work() override { updating = gfsim::sampledRisingEdge(prev, clk); }
  void Xfer() noexcept override {
    count += updating ? 1u : 0u;
    prev = clk;
    updating = false;
  }
  std::uint64_t MaxMacroStep() const noexcept override { return 8; }
  void ApplyMacroStep(std::uint64_t n) noexcept override {
    count += n;
    prev = true;
  }
};

struct TrivialSystem final : gfsim::SimSystem {
  bool Precheck() noexcept override { return true; }
};

void checkPhaseMatrix(int numRoots, bool observe) {
  ClockedRoot a, b;
  TrivialSystem s;
  gfsim::ObservationSlots o;
  gfsim::ObservationDescriptor d{};
  d.groupSize = 1;
  if (observe) {
    if (!o.Configure({&d, 1}, 1) || !s.AttachObservations(o)) std::exit(11);
  }
  if (!s.AddModule(a)) std::exit(12);
  if (numRoots == 2 && !s.AddModule(b)) std::exit(13);
  s.Build();
  s.Reset();
  auto r = s.StepUpTo(1);
  const unsigned expectedPhases = gfsim::singleEdgeSamples ? 1u : 2u;
  if (r.status != gfsim::SimStepResult::Running || r.completedSamples != 1 ||
      s.cycle() != expectedPhases || a.count != 1 ||
      (numRoots == 2 && b.count != 1)) {
    std::cerr << "Phase matrix mismatch roots=" << numRoots << " obs=" << observe
              << " completed=" << r.completedSamples << " cycle=" << s.cycle()
              << " count=" << a.count << "\n";
    std::exit(14);
  }
}

} // namespace

int main() {
  // P0-1: Custom SimSystem::Precheck() must NEVER be bypassed by StepUpTo.
  PrecheckSystem ref, cand;
  while (ref.cycle() < 8 && ref.Step() == gfsim::SimStepResult::Running) {
  }
  std::size_t done = 0;
  gfsim::SimWindowResult lastWin{};
  while (done < 8) {
    lastWin = cand.StepUpTo(8 - done);
    done += lastWin.completedSamples;
    if (lastWin.status != gfsim::SimStepResult::Running) break;
  }
  if (ref.state() != gfsim::SimSystemState::Failed ||
      cand.state() != gfsim::SimSystemState::Failed ||
      lastWin.status != gfsim::SimStepResult::Failed ||
      cand.cycle() != ref.cycle() || cand.cycle() != 2 ||
      cand.a.val != ref.a.val || cand.a.val != 2 ||
      cand.failureInfo().phase != ref.failureInfo().phase) {
    std::cerr << "P0-1 Precheck mismatch: ref=(" << ref.cycle() << ","
              << ref.a.val << ") cand=(" << cand.cycle() << "," << cand.a.val
              << ")\n";
    return 2;
  }

  // P0-2: Single-root, observed, and multi-root full-cycle phase stepping.
  checkPhaseMatrix(1, false);
  checkPhaseMatrix(1, true);
  checkPhaseMatrix(2, false);

  // Incompatible multi-root clock phase counts must fail-closed cleanly.
  {
    ClockedRoot r1(1), r2(2);
    TrivialSystem bad;
    if (!bad.AddModule(r1) || !bad.AddModule(r2)) return 3;
    bad.Build();
    bad.Reset();
    auto res = bad.StepUpTo(1);
    if (res.completedSamples != 0 ||
        res.status != gfsim::SimStepResult::InvalidState) {
      std::cerr << "Expected InvalidState on incompatible multi-root phases\n";
      return 4;
    }
  }

  std::cout << "RUNTIME_PRECHECK_AND_PROBE_PASS\n";
  return 0;
}
"""


TWO_RULES_MLIR = """
!b8 = !ac.bits<8>
module attributes {gfir.contract = 1 : i64} {
  gfir.module @TwoRules() -> (!b8, !b8, !b8)
    attributes {source_owner = {package = "", path = "two_rules.py"},
                input_names = [], output_names = ["xout", "vout", "yout"],
                domains = ["default"]} {
    %zero = "ac.bits.constant4"() {pattern = "00000000"} : () -> !b8
    gfir.var @x init %zero : !b8
    gfir.var @v init %zero : !b8
    gfir.var @y init %zero : !b8
    gfir.rule @a() -> () {
      %x = gfir.read @x : !b8
      %one = "ac.bits.constant4"() {pattern = "00000001"} : () -> !b8
      %nx = "ac.bits.binary"(%x, %one) {opcode = "add"} : (!b8, !b8) -> !b8
      gfir.write @x, %nx : !b8
      gfir.yield
    }
    gfir.rule @b() -> () {
      %x = gfir.read @x : !b8
      %v = gfir.read @v : !b8
      %y = gfir.read @y : !b8
      %one = "ac.bits.constant4"() {pattern = "00000001"} : () -> !b8
      %diff = "ac.bits.binary"(%x, %v) {opcode = "sub"} : (!b8, !b8) -> !b8
      %ny = "ac.bits.binary"(%y, %diff) {opcode = "add"} : (!b8, !b8) -> !b8
      %nv = "ac.bits.binary"(%v, %one) {opcode = "add"} : (!b8, !b8) -> !b8
      gfir.write @y, %ny : !b8
      gfir.write @v, %nv : !b8
      gfir.yield
    }
    %xo = gfir.read @x : !b8
    %vo = gfir.read @v : !b8
    %yo = gfir.read @y : !b8
    gfir.yield %xo, %vo, %yo : !b8, !b8, !b8
  }
  gfir.root @TwoRules kind "module" {domains = [{name = "default", edge = "rising",
    clock = {generated = "pyc_clk"}, reset = {generated = "pyc_rst"}}]}
}
"""


TWO_RULES_REVERSED_MLIR = """
!b8 = !ac.bits<8>
module attributes {gfir.contract = 1 : i64} {
  gfir.module @TwoRules() -> (!b8, !b8, !b8)
    attributes {source_owner = {package = "", path = "two_rules.py"},
                input_names = [], output_names = ["xout", "vout", "yout"],
                domains = ["default"]} {
    %zero = "ac.bits.constant4"() {pattern = "00000000"} : () -> !b8
    gfir.var @x init %zero : !b8
    gfir.var @v init %zero : !b8
    gfir.var @y init %zero : !b8
    gfir.rule @b() -> () {
      %x = gfir.read @x : !b8
      %v = gfir.read @v : !b8
      %y = gfir.read @y : !b8
      %one = "ac.bits.constant4"() {pattern = "00000001"} : () -> !b8
      %diff = "ac.bits.binary"(%x, %v) {opcode = "sub"} : (!b8, !b8) -> !b8
      %ny = "ac.bits.binary"(%y, %diff) {opcode = "add"} : (!b8, !b8) -> !b8
      %nv = "ac.bits.binary"(%v, %one) {opcode = "add"} : (!b8, !b8) -> !b8
      gfir.write @y, %ny : !b8
      gfir.write @v, %nv : !b8
      gfir.yield
    }
    gfir.rule @a() -> () {
      %x = gfir.read @x : !b8
      %one = "ac.bits.constant4"() {pattern = "00000001"} : () -> !b8
      %nx = "ac.bits.binary"(%x, %one) {opcode = "add"} : (!b8, !b8) -> !b8
      gfir.write @x, %nx : !b8
      gfir.yield
    }
    %xo = gfir.read @x : !b8
    %vo = gfir.read @v : !b8
    %yo = gfir.read @y : !b8
    gfir.yield %xo, %vo, %yo : !b8, !b8, !b8
  }
  gfir.root @TwoRules kind "module" {domains = [{name = "default", edge = "rising",
    clock = {generated = "pyc_clk"}, reset = {generated = "pyc_rst"}}]}
}
"""


TWO_RULES_DRIVER_CPP = r"""
#include "pycircuit_system.hpp"
#include <cstdlib>
#include <iostream>

namespace {
void drive(pyc_dut &d, bool rst, bool clk) {
  pyc_dut::Inputs in{};
  in.pyc_7079635f636c6b = pyc_behavior::level(clk);
  in.pyc_7079635f727374 = pyc_behavior::level(rst);
  d.drive(in);
}
void stepCycle(pyc_dut &d, bool rst) {
  drive(d, rst, false);
  if (d.system().Step() != gfsim::SimStepResult::Running) std::exit(2);
  drive(d, rst, true);
  if (d.system().Step() != gfsim::SimStepResult::Running) std::exit(2);
}
pyc_dut::Outputs sampleCommitted(pyc_dut &d) {
  drive(d, false, false);
  if (d.system().Step() != gfsim::SimStepResult::Running) std::exit(2);
  return d.sample();
}
} // namespace

int main(int argc, char **argv) {
  const bool expectFold = !(argc > 1 && std::string(argv[1]) == "--no-fold");
  pyc_dut ref, fast, split;
  for (pyc_dut *p : {&ref, &fast, &split}) {
    p->system().Build();
    p->system().Reset();
    stepCycle(*p, true);
  }
  for (int i = 0; i < 8; ++i) stepCycle(ref, false);

  drive(fast, false, false);
  auto w8 = fast.system().StepUpTo(8);
  if (expectFold) {
    if (w8.completedSamples != 8 || w8.previewedCycles != 7) {
      std::cerr << "Expected k=8 folded=7 on TwoRules, got "
                << w8.completedSamples << " / " << w8.previewedCycles << "\n";
      return 3;
    }
  } else {
    if (fast.system().MaxMacroStep() != 1 || w8.completedSamples != 1) {
      std::cerr << "Expected MaxMacroStep()==1 under faulty Z3\n";
      return 4;
    }
    for (int i = 1; i < 8; ++i) stepCycle(fast, false);
  }

  drive(split, false, false);
  auto w3 = split.system().StepUpTo(3);
  for (std::size_t rem = 8 - w3.completedSamples; rem > 0;) {
    drive(split, false, false);
    auto wr = split.system().StepUpTo(rem);
    rem -= wr.completedSamples;
  }

  const auto oRef = sampleCommitted(ref);
  const auto oFast = sampleCommitted(fast);
  const auto oSplit = sampleCommitted(split);
  if (oRef.xout.value().value() != 8 || oRef.vout.value().value() != 8 ||
      oRef.yout.value().value() != 0 ||
      !pyc_behavior::sameWireValue(oRef.xout, oFast.xout) ||
      !pyc_behavior::sameWireValue(oRef.vout, oFast.vout) ||
      !pyc_behavior::sameWireValue(oRef.yout, oFast.yout) ||
      !pyc_behavior::sameWireValue(oRef.yout, oSplit.yout)) {
    std::cerr << "TwoRules state mismatch: ref=(" << oRef.xout.value().value()
              << "," << oRef.vout.value().value() << ","
              << oRef.yout.value().value() << ") fast_y="
              << oFast.yout.value().value() << "\n";
    return 5;
  }
  std::cout << "TWO_RULES_PASS\n";
  return 0;
}
"""


PARENT_CHILD_MLIR = """
!b8 = !ac.bits<8>
module attributes {gfir.contract = 1 : i64} {
  gfir.module @Child(%a: !b8) -> (!b8)
    attributes {source_owner = {package = "", path = "parent_child.py"},
                input_names = ["a"], output_names = ["o"],
                domains = ["default"]} {
    %zero = "ac.bits.constant4"() {pattern = "00000000"} : () -> !b8
    gfir.var @x init %zero : !b8
    gfir.rule @advance() -> () {
      %x = gfir.read @x : !b8
      %one = "ac.bits.constant4"() {pattern = "00000001"} : () -> !b8
      %nx = "ac.bits.binary"(%x, %one) {opcode = "add"} : (!b8, !b8) -> !b8
      gfir.write @x, %nx : !b8
      gfir.yield
    }
    %xo = gfir.read @x : !b8
    %o = "ac.bits.binary"(%xo, %a) {opcode = "add"} : (!b8, !b8) -> !b8
    gfir.yield %o : !b8
  }
  gfir.module @Parent(%a: !b8) -> (!b8, !b8)
    attributes {source_owner = {package = "", path = "parent_child.py"},
                input_names = ["a"], output_names = ["vout", "yout"],
                domains = ["default"]} {
    %zero = "ac.bits.constant4"() {pattern = "00000000"} : () -> !b8
    gfir.var @v init %zero : !b8
    gfir.var @y init %zero : !b8
    gfir.instance @c of @Child
    %o = gfir.call @c(%a) : (!b8) -> !b8
    gfir.rule @track(%i = %o : !b8) -> () {
      %v = gfir.read @v : !b8
      %y = gfir.read @y : !b8
      %one = "ac.bits.constant4"() {pattern = "00000001"} : () -> !b8
      %diff = "ac.bits.binary"(%i, %v) {opcode = "sub"} : (!b8, !b8) -> !b8
      %ny = "ac.bits.binary"(%y, %diff) {opcode = "add"} : (!b8, !b8) -> !b8
      %nv = "ac.bits.binary"(%v, %one) {opcode = "add"} : (!b8, !b8) -> !b8
      gfir.write @y, %ny : !b8
      gfir.write @v, %nv : !b8
      gfir.yield
    }
    %vo = gfir.read @v : !b8
    %yo = gfir.read @y : !b8
    gfir.yield %vo, %yo : !b8, !b8
  }
  gfir.root @Parent kind "module" {domains = [{name = "default", edge = "rising",
    clock = {generated = "pyc_clk"}, reset = {generated = "pyc_rst"}}]}
}
"""


PARENT_CHILD_DRIVER_CPP = r"""
#include "pycircuit_system.hpp"
#include <cstdlib>
#include <iostream>

namespace {
void drive(pyc_dut &d, std::uint8_t aVal, bool rst, bool clk) {
  pyc_dut::Inputs in{};
  in.a = gfsim::wire<gfsim::Bits<8>>::known(gfsim::Bits<8>{aVal});
  in.pyc_7079635f636c6b = pyc_behavior::level(clk);
  in.pyc_7079635f727374 = pyc_behavior::level(rst);
  d.drive(in);
}
void stepCycle(pyc_dut &d, std::uint8_t aVal, bool rst) {
  drive(d, aVal, rst, false);
  if (d.system().Step() != gfsim::SimStepResult::Running) std::exit(2);
  drive(d, aVal, rst, true);
  if (d.system().Step() != gfsim::SimStepResult::Running) std::exit(2);
}
pyc_dut::Outputs sampleCommitted(pyc_dut &d, std::uint8_t aVal) {
  drive(d, aVal, false, false);
  if (d.system().Step() != gfsim::SimStepResult::Running) std::exit(2);
  return d.sample();
}
} // namespace

int main() {
  pyc_dut ref, fast, split;
  for (pyc_dut *p : {&ref, &fast, &split}) {
    p->system().Build();
    p->system().Reset();
    stepCycle(*p, 1, true);
  }
  for (int i = 0; i < 8; ++i) stepCycle(ref, 1, false);

  drive(fast, 1, false, false);
  auto w8 = fast.system().StepUpTo(8);
  if (w8.completedSamples != 8 || w8.previewedCycles != 7) {
    std::cerr << "Expected k=8 folded=7 on ParentChild, got "
              << w8.completedSamples << " / " << w8.previewedCycles << "\n";
    return 3;
  }

  drive(split, 1, false, false);
  auto w3 = split.system().StepUpTo(3);
  drive(split, 1, false, false);
  auto w5 = split.system().StepUpTo(5);
  if (w3.completedSamples + w5.completedSamples != 8) return 4;

  const auto oRef = sampleCommitted(ref, 1);
  const auto oFast = sampleCommitted(fast, 1);
  const auto oSplit = sampleCommitted(split, 1);
  if (oRef.vout.value().value() != 8 || oRef.yout.value().value() != 8 ||
      !pyc_behavior::sameWireValue(oRef.vout, oFast.vout) ||
      !pyc_behavior::sameWireValue(oRef.yout, oFast.yout) ||
      !pyc_behavior::sameWireValue(oRef.yout, oSplit.yout)) {
    std::cerr << "ParentChild mismatch: ref=(" << oRef.vout.value().value()
              << "," << oRef.yout.value().value() << ") fast_y="
              << oFast.yout.value().value() << "\n";
    return 5;
  }
  std::cout << "PARENT_CHILD_PASS\n";
  return 0;
}
"""


P1_GUARDS_AND_DIV_PY = """# ruff: noqa: F823, F841, N802
import pycircuit as ac


@ac.module
def Shift63AndLock2(run_lock2: ac.u1) -> tuple[ac.u64, ac.u1, ac.u32]:
    x: ac.u64 = 0
    crossed: ac.u1 = 0
    alt: ac.u32 = 0

    @ac.rule
    def step() -> None:
        if run_lock2:
            alt = alt + 1 + (alt >> 2)
        else:
            if (x << 63) >= 0x8000000000000000:
                crossed = 1
            x = x + 1

    return x, crossed, alt


@ac.module
def CombDivLeaf(guard_zero: ac.u1, x: ac.u8) -> ac.u8:
    @ac.rule
    def comb() -> ac.u8:
        return 0 if guard_zero else ((x // x) & 1)

    return comb


@ac.module
def DivFourStateTop(set_guard: ac.u1, x: ac.u8) -> tuple[ac.u8, ac.u1]:
    guard_reg: ac.u1 = 0
    x_marker: ac.u1 = ac.four_state("x")
    div_r = CombDivLeaf(guard_reg, x)

    @ac.rule
    def upd() -> None:
        guard_reg = set_guard

    return div_r, x_marker
"""


OOB_TABLE5_MLIR = """
#n5 = #ac.static_expr<{kind = "literal", value = {kind = "integer", value = #ac.math_int<5>}}>
!t5b8 = !ac.table<[#n5], !ac.bits<8>>
module attributes {gfir.contract = 1 : i64, gfir.profile = "pycircuit-v1"} {
  gfir.module @OobTable5(%idx: !ac.bits<3>) -> (!ac.bits<8>)
    attributes {source_owner = {package = "", path = "oob_table.py"},
                input_names = ["idx"], output_names = ["out"],
                domains = ["default"]} {
    %c55 = "ac.bits.constant"() <{value = #ac.math_int<55>}> : () -> !ac.bits<8>
    %init = "ac.table.splat"(%c55) <{shape = [#n5]}> : (!ac.bits<8>) -> !t5b8
    gfir.var @lut init %init : !t5b8
    %t = gfir.read @lut : !t5b8
    %val, %ok = "ac.table.get"(%t, %idx) : (!t5b8, !ac.bits<3>) -> (!ac.bits<8>, !ac.bits<1>)
    gfir.yield %val : !ac.bits<8>
  }
  gfir.root @OobTable5 kind "module" {domains = [{name = "default", edge = "rising",
    clock = {generated = "pyc_clk"}, reset = {generated = "pyc_rst"}}],
    execution_policy = {reset = "strict"}}
}
"""


P1_GUARDS_DRIVER_CPP = r"""
#include "pycircuit_system.hpp"
#include <cstdlib>
#include <iostream>

namespace {
void drive(pyc_dut &d, bool runLock2, bool rst, bool clk) {
  pyc_dut::Inputs in{};
  in.run_lock2 = pyc_behavior::level(runLock2);
  in.pyc_7079635f636c6b = pyc_behavior::level(clk);
  in.pyc_7079635f727374 = pyc_behavior::level(rst);
  d.drive(in);
}
void stepCycle(pyc_dut &d, bool runLock2, bool rst) {
  drive(d, runLock2, rst, false);
  if (d.system().Step() != gfsim::SimStepResult::Running) std::exit(2);
  drive(d, runLock2, rst, true);
  if (d.system().Step() != gfsim::SimStepResult::Running) std::exit(2);
}
} // namespace

int main() {
  pyc_dut ref, fast;
  for (pyc_dut *p : {&ref, &fast}) {
    p->system().Build();
    p->system().Reset();
    p->system().SetMacroBackoffEnabled(false);
    stepCycle(*p, false, true);
  }

  // P1-1: At x=0, (x << 63) >= 2^63 flips from false (t=0) to true (t=1).
  // MaxMacroStep() MUST clamp to 1 (no int64_t narrowing wrap of +2^63 to -2^63).
  drive(fast, false, false, false);
  if (fast.system().MaxMacroStep() != 1) {
    std::cerr << "P1-1 failed: expected MaxMacroStep()==1 at x=0 for x<<63, got "
              << fast.system().MaxMacroStep() << "\n";
    return 3;
  }
  auto r0 = fast.system().StepUpTo(4);
  if (r0.completedSamples != 1) return 4;
  stepCycle(ref, false, false);

  // At x=1, (1 << 63) >= 2^63 is true (t=1), and at x=2, (2 << 63) == 0 is false!
  drive(fast, false, false, false);
  if (fast.system().MaxMacroStep() != 1) {
    std::cerr << "P1-1 failed at x=1: got " << fast.system().MaxMacroStep() << "\n";
    return 5;
  }
  fast.system().StepUpTo(4);
  stepCycle(ref, false, false);

  // Verify exact parity after crossing.
  drive(ref, false, false, false);
  ref.system().Step();
  drive(fast, false, false, false);
  fast.system().Step();
  if (!pyc_behavior::sameWireValue(ref.sample().result_0, fast.sample().result_0) ||
      !pyc_behavior::sameWireValue(ref.sample().result_1, fast.sample().result_1) ||
      fast.sample().result_1.value().value() != 1) {
    return 6;
  }

  // P1-4: Lock-2 deceptive recurrence s' = s + 1 + (s >> 2) passes Lock 1
  // (0->1->2->3->4) and is rejected by Lock 2 (2->3->4->6) -> MaxMacroStep()==1!
  stepCycle(ref, true, true);
  stepCycle(fast, true, true);
  for (int i = 0; i < 12; ++i) {
    drive(fast, true, false, false);
    if (fast.system().MaxMacroStep() != 1) {
      std::cerr << "P1-4 Lock-2 failed at step " << i << "\n";
      return 7;
    }
    auto w = fast.system().StepUpTo(8);
    if (w.completedSamples != 1) return 8;
    stepCycle(ref, true, false);
    if (!pyc_behavior::sameWireValue(ref.sample().result_2, fast.sample().result_2))
      return 9;
  }

  std::cout << "P1_GUARDS_AND_LOCK2_PASS\n";
  return 0;
}
"""


P1_DIV_DRIVER_CPP = r"""
#include "pycircuit_system.hpp"
#include <cstdlib>
#include <iostream>

namespace {
pyc_dut::Outputs evalSample(pyc_dut &d, bool setGuard, std::uint8_t x,
                            bool rst = false) {
  pyc_dut::Inputs in{};
  in.set_guard = pyc_behavior::level(setGuard);
  in.x = gfsim::wire<gfsim::Bits<8>>::known(gfsim::Bits<8>{x});
  in.pyc_7079635f636c6b = pyc_behavior::level(false);
  in.pyc_7079635f727374 = pyc_behavior::level(rst);
  d.drive(in);
  if (d.system().Step() != gfsim::SimStepResult::Running) std::exit(2);
  const auto out = d.sample();
  in.pyc_7079635f636c6b = pyc_behavior::level(true);
  d.drive(in);
  if (d.system().Step() != gfsim::SimStepResult::Running) std::exit(2);
  return out;
}
} // namespace

int main() {
  pyc_dut dut;
  dut.system().Build();
  dut.system().Reset();
  (void)evalSample(dut, false, 1, true);

  // P1-2: With guard_reg==0 (its reset value!), ((x / x) & 1) at x=1 is known 1
  // (knownMask == 0xFF); switching to x=0 in 4-state mode MUST produce X on bit 0
  // (knownMask == 0xFE), never cached 1 from combinational quiescence!
  const auto s1 = evalSample(dut, false, 1);
  if (!s1.result_0.isFullyKnown() || s1.result_0.value().value() != 1) return 3;

  const auto s0 = evalSample(dut, false, 0);
  if (s0.result_0.isFullyKnown() ||
      s0.result_0.packed().knownMask().value() != 0xFEu) {
    std::cerr << "P1-2 failed: expected knownMask==0xFE on (0/0)&1, got "
              << s0.result_0.packed().knownMask().value() << "\n";
    return 5;
  }

  std::cout << "P1_DIV_FOUR_STATE_PASS\n";
  return 0;
}
"""


OOB_TABLE5_DRIVER_CPP = r"""
#include "pycircuit_system.hpp"
#include <cstdlib>
#include <iostream>

namespace {
pyc_dut::Outputs evalIdx(pyc_dut &d, std::uint8_t idx, bool rst = false) {
  pyc_dut::Inputs in{};
  in.idx = gfsim::wire<gfsim::Bits<3>>::known(gfsim::Bits<3>{idx});
  in.pyc_7079635f636c6b = pyc_behavior::level(false);
  in.pyc_7079635f727374 = pyc_behavior::level(rst);
  d.drive(in);
  if (d.system().Step() != gfsim::SimStepResult::Running) std::exit(2);
  const auto out = d.sample();
  in.pyc_7079635f636c6b = pyc_behavior::level(true);
  d.drive(in);
  if (d.system().Step() != gfsim::SimStepResult::Running) std::exit(2);
  return out;
}
} // namespace

int main() {
  pyc_dut dut;
  dut.system().Build();
  dut.system().Reset();
  (void)evalIdx(dut, 0, true);
  const auto s4 = evalIdx(dut, 4);
  if (!s4.out.isFullyKnown() || s4.out.value().value() != 55) return 3;
  const auto s5 = evalIdx(dut, 5);
  if (s5.out.isFullyKnown()) return 4;
  const auto s7 = evalIdx(dut, 7);
  if (s7.out.isFullyKnown()) return 5;
  std::cout << "P1_OOB_TABLE5_PASS\n";
  return 0;
}
"""


def _emit_raw_gfir_to_cpp(
    work: Path,
    gfir_text: str,
    emitter: str,
    emit_env: dict[str, str] | None = None,
) -> tuple[Path, dict, Path]:
    work.mkdir(parents=True, exist_ok=True)
    gfir_mlir = work / "design.gfir.mlir"
    gfir_mlir.write_text(gfir_text)
    res = _run_checked(
        [emitter, str(gfir_mlir), "--input-stage", "gfir", "--target", "cpp"],
        env=emit_env,
    )
    bundle_json = work / "behavioral.json"
    bundle_json.write_text(res.stdout)
    bundle = json.loads(res.stdout)
    cpp_dir = work / "behavioral"
    _run_checked(
        [
            sys.executable,
            str(ROOT / "tests/compiler/lit/CodeGen/Inputs/unpack_bundle.py"),
            str(bundle_json),
            str(cpp_dir),
        ]
    )
    return gfir_mlir, bundle, cpp_dir


def test_compositional_soundness_and_reviewer_regressions(tmp_path: Path):
    prefix, cli, emitter, gfir_smt, cxx, z3 = _toolchain(tmp_path)

    # 1) P0-1 & P0-2: Runtime Precheck protection + full-cycle phase matrix (2e & 1e).
    rt_cpp = tmp_path / "rt_probe.cpp"
    rt_cpp.write_text(RUNTIME_PRECHECK_AND_PROBE_CPP)
    for tag, extra_flags in [
        ("2phase", []),
        ("1edge", ["-DPYC_GFSIM_SINGLE_EDGE"]),
    ]:
        exe = tmp_path / f"rt_probe_{tag}"
        subprocess.run(
            cxx.split()
            + [
                "-O2",
                "-std=c++20",
                "-pthread",
                *extra_flags,
                f"-I{prefix / 'include'}",
                str(rt_cpp),
                str(prefix / "lib/libpyc6_runtime.a"),
                "-o",
                str(exe),
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        r = subprocess.run([str(exe)], check=True, capture_output=True, text=True)
        assert "RUNTIME_PRECHECK_AND_PROBE_PASS" in r.stdout

    # 2) P0-3: Multi-rule candidate state isolation (both @a,@b and @b,@a orders!).
    for order_tag, mlir_src in [
        ("ab", TWO_RULES_MLIR),
        ("ba", TWO_RULES_REVERSED_MLIR),
    ]:
        wdir = tmp_path / f"two_rules_{order_tag}"
        _, _, cpp_dir = _emit_raw_gfir_to_cpp(wdir, mlir_src, emitter)
        drv = wdir / "driver.cpp"
        drv.write_text(TWO_RULES_DRIVER_CPP)
        exe = wdir / "two_rules_exe"
        subprocess.run(
            cxx.split()
            + [
                "-O2",
                "-std=c++20",
                "-pthread",
                f"-I{prefix / 'include'}",
                f"-I{cpp_dir}",
                str(drv),
                f"@{cpp_dir / 'sources.rsp'}",
                str(prefix / "lib/libpyc6_runtime.a"),
                "-o",
                str(exe),
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        r = subprocess.run([str(exe)], check=True, capture_output=True, text=True)
        assert "TWO_RULES_PASS" in r.stdout

    # 3) P0-4: Parent-child two-phase staging & commit (no premature child mutation).
    pdir = tmp_path / "parent_child"
    _, _, pc_cpp = _emit_raw_gfir_to_cpp(pdir, PARENT_CHILD_MLIR, emitter)
    pc_drv = pdir / "driver.cpp"
    pc_drv.write_text(PARENT_CHILD_DRIVER_CPP)
    pc_exe = pdir / "pc_exe"
    subprocess.run(
        cxx.split()
        + [
            "-O2",
            "-std=c++20",
            "-pthread",
            f"-I{prefix / 'include'}",
            f"-I{pc_cpp}",
            str(pc_drv),
            f"@{pc_cpp / 'sources.rsp'}",
            str(prefix / "lib/libpyc6_runtime.a"),
            "-o",
            str(pc_exe),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    r_pc = subprocess.run([str(pc_exe)], check=True, capture_output=True, text=True)
    assert "PARENT_CHILD_PASS" in r_pc.stdout

    # 4) P0-5: Malformed Z3 mixed `(error ...)\nunsat` and nonzero exit code rejection.
    bad_mixed = tmp_path / "bad_z3_mixed.sh"
    bad_mixed.write_text(
        "#!/usr/bin/env bash\necho '(error \"incompatible sorts\")' && echo unsat\n"
    )
    bad_mixed.chmod(0o755)
    bad_rc4 = tmp_path / "bad_z3_rc4.sh"
    bad_rc4.write_text("#!/usr/bin/env bash\necho unsat\nexit 4\n")
    bad_rc4.chmod(0o755)

    for tag, mock_bin in [("mixed", bad_mixed), ("rc4", bad_rc4)]:
        bcache = tmp_path / f"bad_cache_{tag}"
        bdir = tmp_path / f"bad_z3_{tag}"
        benv = dict(
            os.environ,
            PYCIRCUIT_Z3=str(mock_bin),
            PYCIRCUIT_Z3_CACHE_DIR=str(bcache),
        )
        _, _, bcpp = _emit_raw_gfir_to_cpp(bdir, TWO_RULES_MLIR, emitter, emit_env=benv)
        assert list(bcache.glob("*.z3ans")) == [], f"Polluted cache under {tag}!"
        bdrv = bdir / "driver.cpp"
        bdrv.write_text(TWO_RULES_DRIVER_CPP)
        bexe = bdir / "bad_exe"
        subprocess.run(
            cxx.split()
            + [
                "-O2",
                "-std=c++20",
                "-pthread",
                f"-I{prefix / 'include'}",
                f"-I{bcpp}",
                str(bdrv),
                f"@{bcpp / 'sources.rsp'}",
                str(prefix / "lib/libpyc6_runtime.a"),
                "-o",
                str(bexe),
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        rb = subprocess.run(
            [str(bexe), "--no-fold"], check=True, capture_output=True, text=True
        )
        assert "TWO_RULES_PASS" in rb.stdout

    # 5) P1-1 (64-bit x<<63 slope narrowing) & P1-4 (Lock-2 deceptive recurrence).
    _, _, g_cpp = _compile_and_emit(
        tmp_path / "p1_guards",
        "p1_mod",
        P1_GUARDS_AND_DIV_PY,
        "Shift63AndLock2",
        cli,
        emitter,
    )
    g_drv = tmp_path / "p1_guards" / "driver.cpp"
    g_drv.write_text(P1_GUARDS_DRIVER_CPP)
    g_exe = tmp_path / "p1_guards" / "g_exe"
    subprocess.run(
        cxx.split()
        + [
            "-O2",
            "-std=c++20",
            "-pthread",
            f"-I{prefix / 'include'}",
            f"-I{g_cpp}",
            str(g_drv),
            f"@{g_cpp / 'sources.rsp'}",
            str(prefix / "lib/libpyc6_runtime.a"),
            "-o",
            str(g_exe),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    rg = subprocess.run([str(g_exe)], check=True, capture_output=True, text=True)
    assert "P1_GUARDS_AND_LOCK2_PASS" in rg.stdout

    # 6) P1-2 (4-state division-by-zero X preservation) & P1-3 (5-entry u3 OOB table).
    _, div_bundle, div_cpp = _compile_and_emit(
        tmp_path / "p1_div",
        "p1_mod",
        P1_GUARDS_AND_DIV_PY,
        "DivFourStateTop",
        cli,
        emitter,
    )
    assert div_bundle["needs_four_state"] is True
    div_drv = tmp_path / "p1_div" / "driver.cpp"
    div_drv.write_text(P1_DIV_DRIVER_CPP)
    div_exe = tmp_path / "p1_div" / "div_exe"
    subprocess.run(
        cxx.split()
        + [
            "-O2",
            "-std=c++20",
            "-pthread",
            f"-I{prefix / 'include'}",
            f"-I{div_cpp}",
            str(div_drv),
            f"@{div_cpp / 'sources.rsp'}",
            str(prefix / "lib/libpyc6_runtime.a"),
            "-o",
            str(div_exe),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    rd = subprocess.run([str(div_exe)], check=True, capture_output=True, text=True)
    assert "P1_DIV_FOUR_STATE_PASS" in rd.stdout

    oob_mlir, oob_bundle, oob_cpp = _emit_raw_gfir_to_cpp(
        tmp_path / "p1_oob5", OOB_TABLE5_MLIR, emitter
    )
    assert oob_bundle["needs_four_state"] is True
    smt_oob = _run_checked([gfir_smt, str(oob_mlir), "--verify-two-state"])
    z3_oob = subprocess.run(
        [z3, "-in"], input=smt_oob.stdout, check=True, capture_output=True, text=True
    )
    assert z3_oob.stdout.strip().splitlines()[-1] == "sat"

    oob_drv = tmp_path / "p1_oob5" / "driver.cpp"
    oob_drv.write_text(OOB_TABLE5_DRIVER_CPP)
    oob_exe = tmp_path / "p1_oob5" / "oob_exe"
    subprocess.run(
        cxx.split()
        + [
            "-O2",
            "-std=c++20",
            "-pthread",
            f"-I{prefix / 'include'}",
            f"-I{oob_cpp}",
            str(oob_drv),
            f"@{oob_cpp / 'sources.rsp'}",
            str(prefix / "lib/libpyc6_runtime.a"),
            "-o",
            str(oob_exe),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    ro = subprocess.run([str(oob_exe)], check=True, capture_output=True, text=True)
    assert "P1_OOB_TABLE5_PASS" in ro.stdout
