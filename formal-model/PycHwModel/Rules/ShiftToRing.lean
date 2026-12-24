/-
  SPDX-License-Identifier: BSD-3-Clause
  PycHwModel.Rules.ShiftToRing (Rule R2: `shift_to_ring_fifo`):
  Parameterized once-proof for ALL depths `n > 0` and ALL payload bitwidths `w`:
  Replaces an `n`-stage shift-register FIFO (`ShiftFifo n w`) with a pointer-addressed
  circular ring buffer (`RingFifo n w`) supporting synchronous `clear` (`sync_clear`),
  simultaneous `push + pop` even when `count = n` (full), and exact 4-state `(val, known, z)`
  `ParityEq` payload preservation without resetting `RingFifo.mem` on `clear`.
-/
import PycHwModel.Refinement

namespace PycHwModel.Rules

structure FifoInput (w : Nat) where
  clear  : Bool
  push   : Bool
  pop    : Bool
  inData : FourState w

structure FifoOutput (w : Nat) where
  full    : Bool
  empty   : Bool
  outData : FourState w

def FifoOutputEq {w : Nat} (a b : FifoOutput w) : Prop :=
  a.full = b.full ∧ a.empty = b.empty ∧ FourState.ParityEq a.outData b.outData

structure ShiftState (w : Nat) where
  count : Nat
  slots : Nat → FourState w

structure RingState (w : Nat) where
  head  : Nat
  tail  : Nat
  count : Nat
  mem   : Nat → FourState w

def shiftDoPop (count : Nat) (pop : Bool) : Bool :=
  pop && decide (0 < count)

def shiftDoPush (n count : Nat) (push pop : Bool) : Bool :=
  let dp := shiftDoPop count pop
  push && (decide (count < n) || dp)

def shiftMachine (n w : Nat) : StepMachine (ShiftState w) (FifoInput w) (FifoOutput w) where
  init := { count := 0, slots := fun _ => FourState.ofKnown 0#w }
  observe := fun s _ =>
    { full    := decide (s.count == n)
    , empty   := decide (s.count == 0)
    , outData := if s.count == 0 then FourState.ofKnown 0#w else s.slots 0 }
  ready := fun s inp =>
    let dp := shiftDoPop s.count inp.pop
    decide (s.count < n) || dp
  step := fun s inp =>
    if inp.clear then
      { count := 0, slots := fun _ => FourState.ofKnown 0#w }
    else
      let dp := shiftDoPop s.count inp.pop
      let du := shiftDoPush n s.count inp.push inp.pop
      match dp, du with
      | false, false => s
      | false, true  =>
        { count := s.count + 1
        , slots := fun i => if i == s.count then inp.inData else s.slots i }
      | true, false  =>
        { count := s.count - 1
        , slots := fun i => s.slots (i + 1) }
      | true, true   =>
        { count := s.count
        , slots := fun i => if i == s.count - 1 then inp.inData else s.slots (i + 1) }

/-- RingFifo allows arbitrary uninitialized 4-state `uninitMem` at power-on and never clears `mem` on `clear`! -/
def ringMachine (n w : Nat) (uninitMem : Nat → FourState w) :
    StepMachine (RingState w) (FifoInput w) (FifoOutput w) where
  init := { head := 0, tail := 0, count := 0, mem := uninitMem }
  observe := fun r _ =>
    { full    := decide (r.count == n)
    , empty   := decide (r.count == 0)
    , outData := if r.count == 0 then FourState.ofKnown 0#w else r.mem r.head }
  ready := fun r inp =>
    let dp := shiftDoPop r.count inp.pop
    decide (r.count < n) || dp
  step := fun r inp =>
    if inp.clear then
      { head := 0, tail := 0, count := 0, mem := r.mem }
    else
      let dp := shiftDoPop r.count inp.pop
      let du := shiftDoPush n r.count inp.push inp.pop
      match dp, du with
      | false, false => r
      | false, true  =>
        { head  := r.head
        , tail  := (r.tail + 1) % n
        , count := r.count + 1
        , mem   := fun a => if a == r.tail then inp.inData else r.mem a }
      | true, false  =>
        { head  := (r.head + 1) % n
        , tail  := r.tail
        , count := r.count - 1
        , mem   := r.mem }
      | true, true   =>
        { head  := (r.head + 1) % n
        , tail  := (r.tail + 1) % n
        , count := r.count
        , mem   := fun a => if a == r.tail then inp.inData else r.mem a }

/-- Single-circuit reachable invariant on `ShiftFifo`. -/
def ShiftPre (n w : Nat) (s : ShiftState w) : Prop :=
  s.count ≤ n

/-- Cross-state simulation relation `relation(old, new)` exported to `rule_pack.json`. -/
def ShiftRingRel (n w : Nat) (s : ShiftState w) (r : RingState w) : Prop :=
  s.count = r.count ∧
  r.count ≤ n ∧
  r.head < n ∧
  r.tail = (r.head + r.count) % n ∧
  ∀ i, i < r.count → FourState.ParityEq (s.slots i) (r.mem ((r.head + i) % n))

/-! ### Modular pointer arithmetic lemmas (`∀ n > 0`, no fixed-width assumption) -/

theorem add_mod_of_lt {h a n : Nat} (hh : h < n) (ha : a < n) :
    (h + a) % n = if h + a < n then h + a else h + a - n := by
  split
  · rename_i hlt
    exact Nat.mod_eq_of_lt hlt
  · rename_i hge
    have hsplit : h + a = (h + a - n) + n := by omega
    have hsub_lt : h + a - n < n := by omega
    have hmod : (h + a) % n = ((h + a - n) + n) % n := congrArg (· % n) hsplit
    rw [hmod, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hsub_lt

theorem mod_add_ne_of_lt {h a b n : Nat} (hh : h < n) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    (h + a) % n ≠ (h + b) % n := by
  rw [add_mod_of_lt hh ha, add_mod_of_lt hh hb]
  split <;> split <;> omega

theorem mod_step_offset {h i n : Nat} (_hn : 0 < n) :
    ((h + 1) % n + i) % n = (h + (i + 1)) % n := by
  have h1 : ((h + 1) % n + i % n) % n = (h + 1 + i) % n := (Nat.add_mod (h + 1) i n).symm
  have h2 : ((h + 1) % n + i) % n = ((h + 1) % n + i % n) % n := by
    rw [Nat.add_mod ((h + 1) % n) i n, Nat.mod_mod_of_dvd _ (Nat.dvd_refl n)]
  have h3 : h + 1 + i = h + (i + 1) := by omega
  rw [h2, h1, h3]

theorem mod_tail_step {h c n : Nat} :
    ((h + c) % n + 1) % n = (h + (c + 1)) % n := by
  have h1 : ((h + c) % n + 1 % n) % n = (h + c + 1) % n := (Nat.add_mod (h + c) 1 n).symm
  have h2 : ((h + c) % n + 1) % n = ((h + c) % n + 1 % n) % n := by
    rw [Nat.add_mod ((h + c) % n) 1 n, Nat.mod_mod_of_dvd _ (Nat.dvd_refl n)]
  have h3 : h + c + 1 = h + (c + 1) := by omega
  rw [h2, h1, h3]

/--
  Parameterized Theorem (`R2`):
  For ALL depths `n > 0`, ALL bitwidths `w`, and ANY uninitialized 4-state SRAM/array
  contents `uninitMem`, `ringMachine n w uninitMem` refines `shiftMachine n w` with
  exact 4-state `ParityEq` outputs and identical `ready` behavior across all cycles.
-/
theorem shift_to_ring_refines (n w : Nat) (hn : 0 < n) (uninitMem : Nat → FourState w) :
    GuardedStatefulRefines
      (shiftMachine n w)
      (ringMachine n w uninitMem)
      FifoOutputEq
      (ShiftPre n w)
      (fun _ _ => True)
      (ShiftRingRel n w) where
  init_pre := by
    simp [shiftMachine, ShiftPre]
  init_rel := by
    refine ⟨rfl, Nat.zero_le n, hn, ?_, ?_⟩
    · simp [ringMachine]
    · intro i hi
      simp [ringMachine] at hi
  step_pre := by
    intro s inp hpre _
    dsimp only [shiftMachine, ShiftPre] at hpre ⊢
    cases inp.clear with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hdp : shiftDoPop s.count inp.pop <;> cases hdu : shiftDoPush n s.count inp.push inp.pop
      · exact hpre
      · simp only [shiftDoPush, hdp, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at hdu
        dsimp only []
        omega
      · dsimp only []
        omega
      · exact hpre
  step_rel := by
    intro s r inp _ _ hrel
    rcases hrel with ⟨hcnt, hle, hhead, htail, hslots⟩
    dsimp only [shiftMachine, ringMachine]
    cases inp.clear with
    | true =>
      simp only [↓reduceIte]
      dsimp only [ShiftRingRel]
      refine ⟨rfl, Nat.zero_le n, hn, ?_, ?_⟩
      · simp
      · intro i hi; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hcnt]
      cases hdp : shiftDoPop r.count inp.pop <;> cases hdu : shiftDoPush n r.count inp.push inp.pop
      · dsimp only [ShiftRingRel]
        exact ⟨hcnt, hle, hhead, htail, hslots⟩
      · -- Push only (`do_pop = false, do_push = true`) -> `r.count < n`
        dsimp only [ShiftRingRel]
        have hlt : r.count < n := by
          simp only [shiftDoPush, hdp, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at hdu
          exact hdu.2
        refine ⟨rfl, by omega, hhead, ?_, ?_⟩
        · rw [htail]
          exact mod_tail_step
        · intro i hi
          by_cases hic : i = r.count
          · subst hic
            simp [htail, FourState.ParityEq.refl]
          · have hi_lt : i < r.count := by omega
            have hne_c : i ≠ r.count := hic
            have haddr_ne : (r.head + i) % n ≠ r.tail := by
              rw [htail]
              exact mod_add_ne_of_lt hhead (by omega) hlt hne_c
            have hbeq_c : (i == r.count) = false := beq_false_of_ne hne_c
            have hbeq_a : ((r.head + i) % n == r.tail) = false := beq_false_of_ne haddr_ne
            simp only [hbeq_c, hbeq_a, Bool.false_eq_true, ↓reduceIte]
            exact hslots i hi_lt
      · -- Pop only (`do_pop = true, do_push = false`) -> `0 < r.count`
        dsimp only [ShiftRingRel]
        have hpos : 0 < r.count := by
          simp only [shiftDoPop, Bool.and_eq_true, decide_eq_true_eq] at hdp
          exact hdp.2
        refine ⟨rfl, by omega, Nat.mod_lt _ hn, ?_, ?_⟩
        · rw [htail, mod_step_offset hn]
          have hc : r.count - 1 + 1 = r.count := by omega
          rw [hc]
        · intro i hi
          rw [mod_step_offset hn]
          exact hslots (i + 1) (by omega)
      · -- Simultaneous Push + Pop (`do_pop = true, do_push = true`, valid even when `r.count = n`)
        dsimp only [ShiftRingRel]
        have hpos : 0 < r.count := by
          simp only [shiftDoPop, Bool.and_eq_true, decide_eq_true_eq] at hdp
          exact hdp.2
        refine ⟨rfl, hle, Nat.mod_lt _ hn, ?_, ?_⟩
        · rw [htail, mod_tail_step, mod_step_offset hn]
        · intro i hi
          rw [mod_step_offset hn]
          by_cases hic : i = r.count - 1
          · subst hic
            have hc1 : r.count - 1 + 1 = r.count := by omega
            simp [hc1, htail, FourState.ParityEq.refl]
          · have hi1_lt : i + 1 < r.count := by omega
            have hbeq_c : (i == r.count - 1) = false := beq_false_of_ne hic
            have haddr_ne : (r.head + (i + 1)) % n ≠ r.tail := by
              rw [htail]
              by_cases hfull : r.count = n
              · rw [hfull, Nat.add_mod_right, Nat.mod_eq_of_lt hhead]
                have hne := mod_add_ne_of_lt hhead (a := i + 1) (b := 0) (by omega) hn (by omega)
                simp only [Nat.add_zero, Nat.mod_eq_of_lt hhead] at hne
                exact hne
              · have hcnt_lt : r.count < n := by omega
                exact mod_add_ne_of_lt hhead (by omega) hcnt_lt (by omega)
            have hbeq_a : ((r.head + (i + 1)) % n == r.tail) = false := beq_false_of_ne haddr_ne
            simp only [hbeq_c, hbeq_a, Bool.false_eq_true, ↓reduceIte]
            exact hslots (i + 1) hi1_lt
  obs_eq := by
    intro s r _ _ _ hrel
    rcases hrel with ⟨hcnt, _, hhead, _, hslots⟩
    dsimp only [shiftMachine, ringMachine, FifoOutputEq]
    rw [hcnt]
    refine ⟨rfl, rfl, ?_⟩
    by_cases hz : r.count = 0
    · simp [hz, FourState.ParityEq.refl]
    · have hpos : 0 < r.count := by omega
      have hbeq : (r.count == 0) = false := beq_false_of_ne hz
      try simp only [hz, ↓reduceIte]
      try simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have h0 := hslots 0 hpos
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hhead] at h0
      exact h0
  ready_ok := by
    intro s r inp _ _ hrel hrdy
    rcases hrel with ⟨hcnt, _, _, _, _⟩
    simp only [shiftMachine, ringMachine] at hrdy ⊢
    rw [← hcnt]
    exact hrdy

end PycHwModel.Rules
