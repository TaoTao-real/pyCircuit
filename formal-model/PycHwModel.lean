/-
  SPDX-License-Identifier: BSD-3-Clause
  PycHwModel: Standalone Lean 4 Hardware Semantics & Parameterized Stateful Rewrite Proofs
  for Verified pyCircuit ("Discover Once, Prove Once, Reuse Everywhere").
-/
import PycHwModel.FourState
import PycHwModel.Refinement
import PycHwModel.Rules.ShiftToRing
import PycHwModel.Rules.MaskIsolatedTable

#print axioms PycHwModel.FourState.ParityEq.trans
#print axioms PycHwModel.FourState.select_masks_unknown_branch
#print axioms PycHwModel.GuardedStatefulRefines.trace_sound
#print axioms PycHwModel.Rules.shift_to_ring_refines
#print axioms PycHwModel.Rules.mask_isolated_table_refines
