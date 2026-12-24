/-
  SPDX-License-Identifier: BSD-3-Clause
  PycHwModel.Rules.MaskIsolatedTable (Rule R4: `mask_isolated_unreset_table`):
  Parameterized 4-state once-proof for ALL table depths `n > 0`, ALL payload bitwidths `w`,
  and ANY arbitrary uninitialized 4-state `X`/`Z` array contents `uninitMem`:

  Models real `pyCircuit` designs such as:
    - `designs/wse/wse-lite/model/rx.py` (`seen: ac.bits[64] = 0` + `next_segment: ac.table[64, ac.u32] = 0`)
    - `examples/rob/rob.py` (`entries = ac.table[4, Entry](init=0)` + `if request.flush: entries = 0`)

  Proves that stripping `init=0` and synchronous `epoch_clear` splat-zeroing from the `n × w`
  payload `Table` (resetting/clearing ONLY the `n`-bit `seen/valid` bitmap) preserves exact
  4-state `ParityEq` across all cycles with ZERO `X`/`Z` leakage, unlocking `1R1W SRAM`
  (`ac.sync_mem`) lowering and eliminating `n × w` reset/flush MUX trees.
-/
import PycHwModel.Refinement

namespace PycHwModel.Rules

structure MaskedTableInput (w : Nat) where
  epochClear : Bool
  wrEn       : Bool
  idx        : Nat
  wrData     : FourState w

structure MaskedTableOutput (w : Nat) where
  rdSeen : Bool
  rdData : FourState w

def MaskedTableOutputEq {w : Nat} (a b : MaskedTableOutput w) : Prop :=
  a.rdSeen = b.rdSeen ∧ FourState.ParityEq a.rdData b.rdData

structure MaskedTableState (w : Nat) where
  seen  : Nat → Bool
  table : Nat → FourState w

/-- Baseline: resets all `table` entries to known `0` at init and on every `epochClear`. -/
def fullResetTableMachine (n w : Nat) :
    StepMachine (MaskedTableState w) (MaskedTableInput w) (MaskedTableOutput w) where
  init :=
    { seen  := fun _ => false
    , table := fun _ => FourState.ofKnown 0#w }
  observe := fun s inp =>
    let flag := if inp.idx < n then s.seen inp.idx else false
    let cond : FourState 1 := FourState.ofKnown (if flag then 1#1 else 0#1)
    { rdSeen := flag
    , rdData := FourState.select cond (s.table inp.idx) (FourState.ofKnown 0#w) }
  ready := fun _ _ => true
  step := fun s inp =>
    if inp.epochClear then
      { seen  := fun _ => false
      , table := fun _ => FourState.ofKnown 0#w }
    else if inp.wrEn && decide (inp.idx < n) then
      { seen  := fun i => if i == inp.idx then true else s.seen i
      , table := fun i => if i == inp.idx then inp.wrData else s.table i }
    else
      s

/--
  Rewritten target: `table` starts in arbitrary 4-state `uninitMem` (containing `X`/`Z` bits!)
  and NEVER resets or clears `table` on `epochClear` — only `seen` clears!
-/
def maskIsolatedTableMachine (n w : Nat) (uninitMem : Nat → FourState w) :
    StepMachine (MaskedTableState w) (MaskedTableInput w) (MaskedTableOutput w) where
  init :=
    { seen  := fun _ => false
    , table := uninitMem }
  observe := fun u inp =>
    let flag := if inp.idx < n then u.seen inp.idx else false
    let cond : FourState 1 := FourState.ofKnown (if flag then 1#1 else 0#1)
    { rdSeen := flag
    , rdData := FourState.select cond (u.table inp.idx) (FourState.ofKnown 0#w) }
  ready := fun _ _ => true
  step := fun u inp =>
    if inp.epochClear then
      { seen  := fun _ => false
      , table := u.table }
    else if inp.wrEn && decide (inp.idx < n) then
      { seen  := fun i => if i == inp.idx then true else u.seen i
      , table := fun i => if i == inp.idx then inp.wrData else u.table i }
    else
      u

/-- Cross-state 4-state X-isolation simulation relation `relation(old, new)`. -/
def MaskTableRel (n w : Nat) (s u : MaskedTableState w) : Prop :=
  (∀ i, i < n → s.seen i = u.seen i) ∧
  (∀ i, i < n → u.seen i = true → FourState.ParityEq (s.table i) (u.table i))

/--
  Parameterized Theorem (`R4`):
  For ALL `n, w : Nat` and ANY arbitrary 4-state uninitialized memory `uninitMem`
  (including all-`X` or all-`Z`), `maskIsolatedTableMachine n w uninitMem` refines
  `fullResetTableMachine n w` with exact 4-state `ParityEq` outputs across all cycles.
-/
theorem mask_isolated_table_refines (n w : Nat) (uninitMem : Nat → FourState w) :
    GuardedStatefulRefines
      (fullResetTableMachine n w)
      (maskIsolatedTableMachine n w uninitMem)
      MaskedTableOutputEq
      (fun _ => True)
      (fun _ _ => True)
      (MaskTableRel n w) where
  init_pre := trivial
  init_rel := by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro i _ hseen
    simp [maskIsolatedTableMachine] at hseen
  step_pre := fun _ _ _ _ => trivial
  step_rel := by
    intro s u inp _ _ hrel
    rcases hrel with ⟨hseen, htbl⟩
    dsimp only [fullResetTableMachine, maskIsolatedTableMachine]
    cases inp.epochClear with
    | true =>
      simp only [↓reduceIte]
      dsimp only [MaskTableRel]
      refine ⟨fun _ _ => rfl, ?_⟩
      intro i _ hs
      cases hs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hwe : (inp.wrEn && decide (inp.idx < n)) with
      | false =>
        exact ⟨hseen, htbl⟩
      | true =>
        dsimp only [MaskTableRel]
        refine ⟨?_, ?_⟩
        · intro i hi
          by_cases heq : i = inp.idx
          · subst heq; simp
          · have hb : (i == inp.idx) = false := beq_false_of_ne heq
            simp [hb, hseen i hi]
        · intro i hi hsi
          by_cases heq : i = inp.idx
          · subst heq
            simp [FourState.ParityEq.refl]
          · have hb : (i == inp.idx) = false := beq_false_of_ne heq
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsi ⊢
            exact htbl i hi hsi
  obs_eq := by
    intro s u inp _ _ hrel
    rcases hrel with ⟨hseen, htbl⟩
    dsimp only [fullResetTableMachine, maskIsolatedTableMachine, MaskedTableOutputEq]
    by_cases hlt : inp.idx < n
    · have hs_eq : s.seen inp.idx = u.seen inp.idx := hseen inp.idx hlt
      refine ⟨by simp [hlt, hs_eq], ?_⟩
      simp only [hlt, ↓reduceIte, hs_eq]
      apply FourState.select_known_bool_congr (u.seen inp.idx)
      · intro htrue
        exact htbl inp.idx hlt htrue
      · intro _
        exact FourState.ParityEq.refl _
    · refine ⟨by simp [hlt], ?_⟩
      simp only [hlt, ↓reduceIte]
      exact FourState.ParityEq.refl _
  ready_ok := fun _ _ _ _ _ _ hr => hr

end PycHwModel.Rules
