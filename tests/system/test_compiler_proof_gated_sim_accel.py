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
from pathlib import Path

import pytest

pytestmark = pytest.mark.system
ROOT = Path(__file__).resolve().parents[2]


SOC_DESIGN_PY = '''# ruff: noqa: F823, F841, N802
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
'''


SOC_DRIVER_CPP = r'''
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
'''


FAULT_NON_AFFINE_PY = '''# ruff: noqa: F823, F841, N802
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
'''


FAULT_DRIVER_CPP = r'''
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
'''


X_LEAK_PY = '''# ruff: noqa: F823, F841, N802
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
'''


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
    res = subprocess.run(cmd, capture_output=True, text=True, **kwargs)
    assert res.returncode == 0, (
        f"Command {cmd} failed (rc={res.returncode}):\n"
        f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
    )
    return res


def _compile_and_emit(
    work: Path, src_name: str, src_code: str, top_sym: str, cli: str, emitter: str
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
        [emitter, str(gfir_mlir), "--input-stage", "gfir", "--target", "cpp"]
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
    gfir_mlir, bundle, cpp_dir = _compile_and_emit(
        tmp_path / "soc", "soc", SOC_DESIGN_PY, "SoCTop", cli, emitter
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

    # 2) Compile-time Z3 inductive macro-step certificates in generated header.
    support_hpp = (cpp_dir / "pycircuit_support.hpp").read_text()
    certs = [
        line
        for line in support_hpp.splitlines()
        if "[PYC-FORMAL-MACROSTEP]" in line
    ]
    assert len(certs) >= 4, f"Expected Z3 macro-step certificates, got: {certs}"
    authorized = [c for c in certs if "z3=unsat affine_authorized=1" in c]
    assert len(authorized) >= 4, f"Expected >=4 UNSAT authorized states, got: {certs}"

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

    # Part A: Fault-injected 2-step-deceptive non-affine counter + LFSR -> Z3 SAT -> MaxMacroStep() == 1.
    _, _, fault_cpp = _compile_and_emit(
        tmp_path / "fault",
        "fault_mod",
        FAULT_NON_AFFINE_PY,
        "FaultNonAffine",
        cli,
        emitter,
    )
    support_hpp = (fault_cpp / "pycircuit_support.hpp").read_text()
    certs = [
        line
        for line in support_hpp.splitlines()
        if "[PYC-FORMAL-MACROSTEP]" in line
    ]
    assert len(certs) == 2, f"Expected 2 state certificates, got: {certs}"
    assert all("affine_authorized=0" in c for c in certs), (
        f"Z3 MUST reject both deceptive non-affine states: {certs}"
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
