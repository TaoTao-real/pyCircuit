# Verified Stateful Rewrites and NDF Contract Gate

pyCircuit separates microarchitectural stateful optimizations into three
decoupled components so compile-time verification remains deterministic,
sub-second, and free of LLM or interactive theorem-prover runtime overhead:

1. **Offline Lean 4 Hardware Model (`formal-model/PycHwModel`)**:
   formalizes 3-plane `(value, known, z)` four-state Kleene bit-vector and
   table semantics (`FourState.lean`), guarded step-machine refinement
   (`Refinement.lean`), and parameterized soundness theorems for all widths and
   depths (`Rules/ShiftToRing.lean` and `Rules/MaskIsolatedTable.lean`), backed
   by a three-way differential oracle (`pyc-fourstate-oracle`) aligned against
   `include/gfsim/four_state.h` and `pycircuit.formal` Z3 `QF_ABV` semantics.
2. **Static Rule Pack (`python/pycircuit/formal/rules/rule_pack.json`)**:
   binds each rule (`shift_to_ring_fifo`, `mask_isolated_unreset_table`) to its
   Lean 4 theorem, structural and semantic preconditions, parameterized state
   coupling relation `R(old, new)`, and 7nm ASAP7 cost-model thresholds.
3. **Online Zero-LLM `UseSiteChecker` and `receipt.lock`
   (`python/pycircuit/formal/stateful_rewrites.py`)**:
   checks structural SSA preconditions, proves single-circuit non-vacuity and
   invariants, validates the instantiated 1-step four-state `R(old, new)` miter
   in `QF_ABV` Z3, and caches verified applications in `receipt.lock` keyed by
   fixed-point transitive state-cone digests.

## Opt-in `contract={...}` Frontend Metadata

`@ac.module`, `@ac.rule`, and `@ac.method` accept an optional keyword-only
`contract={...}` literal dictionary:

```python
import pycircuit as ac


@ac.module(
    contract={
        "ndf_implements": ["REQ-L2-001"],
        "ndf_options": ["OPT-RING-001"],
        "rewrite_policy": "lockstep",
    }
)
def ShiftFifo(...):
    ...
```

`contract={...}` carries pure declarative metadata with zero fanout into the
hardware observation cone:

- `ndf_implements`, `ndf_verifies`, `ndf_options`: projected directly into NDF
  `0.2` traceability checks during `pycircuit spec-check`.
- `rewrite_policy`: `"lockstep"` (default cycle-exact stateful rewrites),
  `"elastic"` (cycle-retimed rewrites), or `"forbid"` (blocks stateful rewrites
  and fails `pycircuit spec-check --formal-evidence` if any applied rewrite is
  recorded on that module).

## CLI Audit and Four-Act Demo

Run compile-time rewrite verification or the self-contained four-act flagship
demo via:

```bash
python3 -m pycircuit.formal rewrite-audit --source path/to/design.py --receipt-lock receipt.lock
python3 -m pycircuit.formal demo
```
