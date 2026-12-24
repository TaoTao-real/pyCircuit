# `pyc-hw-model`: Standalone Lean 4 Hardware Semantics & Stateful Rewrite Rules

`formal-model/` houses `PycHwModel`, the offline Lean 4 formal semantics kernel and
parameterized stateful rewrite proofs for `pyCircuit`.

## Decoupled Three-Part Architecture

1. **`PycHwModel/FourState.lean`**: Exact 3-plane `(val, known, z)` Kleene four-state
   bitvector semantics aligned bit-for-bit with `include/gfsim/four_state.h` and
   `compiler/tools/gfir-smt.cpp`.
2. **`PycHwModel/Refinement.lean`**: Synchronous `StepMachine` transition semantics and
   the `GuardedStatefulRefines` multi-cycle trace soundness theorem (`trace_sound`),
   covering both 4-state `ParityEq` output preservation and handshake `ready` non-degradation.
3. **`PycHwModel/Rules/`**: Parameterized once-proofs (`0 sorry`, `0` custom axioms) for
   arbitrary `(n, w)`:
   - `ShiftToRing.lean` (`shift_to_ring_fifo`): `n`-stage shift-register FIFO to
     pointer-addressed circular ring buffer with `sync_clear` hook and unreset array storage.
   - `MaskIsolatedTable.lean` (`mask_isolated_unreset_table`): 4-state `X`-isolation proof
     eliminating full-table `init=0` and synchronous `epoch_clear` splat-zeroing when reads
     are guarded by an `n`-bit `seen/valid` bitmap.

## Building & Differential Oracle Verification

End users of `pycircuit` do **not** need Lean 4 installed: verified rule descriptors are
compiled once into static `python/pycircuit/formal/rules/rule_pack.json` manifests and
checked at each compile use-site via single-circuit preconditions plus a 1-step 4-state
`relation(old, new)` Z3 witness miter.

Rule authors verify `PycHwModel` and the 3-way (`C++20 == Lean 4 == Z3`) differential
oracle via:

```bash
cd formal-model
lake build
lake exe pyc-fourstate-oracle < vectors.txt
```
