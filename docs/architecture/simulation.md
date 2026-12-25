# Simulation

Generated C++ sources build as `pycircuit_modules` and link the shared Runtime.
Runtime-only consumers do not require LLVM; CompilerDev requires LLVM/MLIR
22.1.8. The generated typed `pyc_dut` exposes inputs and outputs to a host driver.

The host uses the shared SystemRunner, owns stimuli and explicit clock/reset
levels, and supplies a finite run limit. A Step samples the design during Work
and then commits successful proposals in Xfer. `sample()` returns that Work
result; it does not reevaluate outputs after the commit. The following Work
sees the new state. Failed whole-system checks discard pending state and clock
history before any commit.

When boundary inputs remain constant across multiple clock cycles and the caller
only samples root outputs at the end of the window, a host driver may invoke
`SimSystem::StepUpTo(maxCycles)`. `SimSystem::MaxSystemMacroStep` defaults to
`1` so custom `Precheck` subclasses never skip per-cycle checks; generated
check-free systems and root modules authorize `k > 1` only when compile-time SMT
verification certifies an exact multi-cycle horizon. Macro-step staging isolates
per-rule candidate writes and commits the module hierarchy in two phases before
executing the boundary cycle through `Step()`. Whenever checks, observations,
multi-root composition, active memory or FIFO writes, or unproved transitions
apply, `StepUpTo` executes one complete clock cycle across all roots without
interior folding.

C++ and Verilog use the same final IR, source ownership and standard storage
semantics. Verilator validates supported two-state RTL behavior. Native
four-state checks and applicable Icarus tests provide separate X/Z evidence.
Independent reference models live under tests, outside the DUT and compiler.

Start with the [counter tutorial](../getting-started/tutorial.md). Use
[testing and gates](../development/testing-and-gates.md) for the API/example
entrypoints and nightly matrices.
