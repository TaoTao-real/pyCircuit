/-
  SPDX-License-Identifier: BSD-3-Clause
  PycHwModel.FourState: Standalone Lean 4 formalization of pyCircuit's 3-plane
  four-state Kleene hardware algebra (`include/gfsim/four_state.h`).

  Representation planes for width `w`:
    - `val`   : stored payload bits
    - `known` : 1 where bit is known (0 or 1), 0 where unknown (X or Z)
    - `z`     : 1 where bit is high-impedance (Z), 0 otherwise
    - `inv`   : `(known &&& z) = 0#w` (a bit cannot be both known and Z)
-/

namespace PycHwModel

structure FourState (w : Nat) where
  val   : BitVec w
  known : BitVec w
  z     : BitVec w
  inv   : known &&& z = 0#w
  deriving DecidableEq, Repr

namespace FourState

theorem bitvec_and_zero_right (x : BitVec w) : x &&& 0#w = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp

theorem bitvec_zero_and_left (x : BitVec w) : 0#w &&& x = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp

theorem bitvec_subset_disjoint {k z k' z' : BitVec w}
    (hinv : k &&& z = 0#w)
    (hk : ∀ i : Fin w, k'.getLsbD i = true → k.getLsbD i = true)
    (hz : ∀ i : Fin w, z'.getLsbD i = true → z.getLsbD i = true) :
    k' &&& z' = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases hk' : k'.getLsbD i with
  | false => simp
  | true =>
    cases hz' : z'.getLsbD i with
    | false => simp
    | true =>
      have h1 : k.getLsbD i = true := hk i hk'
      have h2 : z.getLsbD i = true := hz i hz'
      have h0 := congrArg (fun b => b.getLsbD i) hinv
      simp [h1, h2] at h0

/-- Construct a fully known 2-state value (`known = allOnes`, `z = 0`). -/
def ofKnown (v : BitVec w) : FourState w :=
  { val := v
  , known := BitVec.allOnes w
  , z := 0#w
  , inv := bitvec_and_zero_right _ }

/-- Construct an all-X unknown value (`known = 0`, `z = 0`). -/
def unknown (v : BitVec w := 0#w) : FourState w :=
  { val := v
  , known := 0#w
  , z := 0#w
  , inv := bitvec_zero_and_left _ }

/-- Construct an all-Z high-impedance value (`known = 0`, `z = allOnes`). -/
def highImpedance (v : BitVec w := 0#w) : FourState w :=
  { val := v
  , known := 0#w
  , z := BitVec.allOnes w
  , inv := bitvec_zero_and_left _ }

/-- Construct from explicit masks, masking `z` by `~~~known` if needed. -/
def fromDisjointMasks (v k z : BitVec w) : FourState w :=
  { val := v
  , known := k
  , z := z &&& ~~~k
  , inv := by
      apply BitVec.eq_of_getLsbD_eq
      intro i
      simp [i.isLt]
      cases k.getLsbD i <;> simp }

def isFullyKnown (x : FourState w) : Bool :=
  x.known == BitVec.allOnes w

/-- Boolean case-equality (`parityEquivalent` in `include/gfsim/four_state.h`). -/
def parityEquivalent (a b : FourState w) : Bool :=
  (a.known == b.known) && (a.z == b.z) && (((a.val ^^^ b.val) &&& a.known) == 0#w)

/-- Propositional four-state observational equivalence (`===` / `case_eq`). -/
def ParityEq (a b : FourState w) : Prop :=
  a.known = b.known ∧ a.z = b.z ∧ ((a.val ^^^ b.val) &&& a.known) = 0#w

theorem ParityEq.refl (a : FourState w) : ParityEq a a := by
  refine ⟨rfl, rfl, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp

theorem ParityEq.symm {a b : FourState w} (h : ParityEq a b) : ParityEq b a := by
  rcases h with ⟨hk, hz, hv⟩
  refine ⟨hk.symm, hz.symm, ?_⟩
  rw [← hk]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  have hi := congrArg (fun x => x.getLsbD i) hv
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi ⊢
  revert hi
  cases a.val.getLsbD i <;> cases b.val.getLsbD i <;> cases a.known.getLsbD i <;> decide

theorem ParityEq.trans {a b c : FourState w}
    (hab : ParityEq a b) (hbc : ParityEq b c) : ParityEq a c := by
  rcases hab with ⟨hk1, hz1, hv1⟩
  rcases hbc with ⟨hk2, hz2, hv2⟩
  refine ⟨hk1.trans hk2, hz1.trans hz2, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i
  have h1 := congrArg (fun x => x.getLsbD i) hv1
  have h2 := congrArg (fun x => x.getLsbD i) hv2
  rw [← hk1] at h2
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h1 h2 ⊢
  revert h1 h2
  cases a.val.getLsbD i <;> cases b.val.getLsbD i <;> cases c.val.getLsbD i <;>
    cases a.known.getLsbD i <;> decide

theorem parityEquivalent_iff (a b : FourState w) :
    parityEquivalent a b = true ↔ ParityEq a b := by
  unfold parityEquivalent ParityEq
  simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Kleene bitwise NOT (`gfsim::bit_not`). -/
def bitNot (a : FourState w) : FourState w :=
  { val := ~~~a.val
  , known := a.known
  , z := 0#w
  , inv := bitvec_and_zero_right _ }

/-- Kleene bitwise AND (`gfsim::bit_and`): `0 & X = 0`, `0 & Z = 0`. -/
def bitAnd (lhs rhs : FourState w) : FourState w :=
  let zero := (lhs.known &&& ~~~lhs.val) ||| (rhs.known &&& ~~~rhs.val)
  let one  := lhs.known &&& lhs.val &&& rhs.known &&& rhs.val
  { val := lhs.val &&& rhs.val
  , known := zero ||| one
  , z := 0#w
  , inv := bitvec_and_zero_right _ }

/-- Kleene bitwise OR (`gfsim::bit_or`): `1 | X = 1`, `1 | Z = 1`. -/
def bitOr (lhs rhs : FourState w) : FourState w :=
  let one  := (lhs.known &&& lhs.val) ||| (rhs.known &&& rhs.val)
  let zero := lhs.known &&& ~~~lhs.val &&& rhs.known &&& ~~~rhs.val
  { val := lhs.val ||| rhs.val
  , known := zero ||| one
  , z := 0#w
  , inv := bitvec_and_zero_right _ }

/-- Kleene bitwise XOR (`gfsim::bit_xor`). -/
def bitXor (lhs rhs : FourState w) : FourState w :=
  { val := lhs.val ^^^ rhs.val
  , known := lhs.known &&& rhs.known
  , z := 0#w
  , inv := bitvec_and_zero_right _ }

/-- Strict arithmetic operators (`gfsim::add`, `sub`, `mul`, `udiv`, `urem`). -/
def add (lhs rhs : FourState w) : FourState w :=
  if !lhs.isFullyKnown || !rhs.isFullyKnown then unknown 0#w
  else ofKnown (lhs.val + rhs.val)

def sub (lhs rhs : FourState w) : FourState w :=
  if !lhs.isFullyKnown || !rhs.isFullyKnown then unknown 0#w
  else ofKnown (lhs.val - rhs.val)

def mul (lhs rhs : FourState w) : FourState w :=
  if !lhs.isFullyKnown || !rhs.isFullyKnown then unknown 0#w
  else ofKnown (lhs.val * rhs.val)

def udiv (lhs rhs : FourState w) : FourState w :=
  if !lhs.isFullyKnown || !rhs.isFullyKnown || rhs.val == 0#w then unknown 0#w
  else ofKnown (lhs.val / rhs.val)

def urem (lhs rhs : FourState w) : FourState w :=
  if !lhs.isFullyKnown || !rhs.isFullyKnown || rhs.val == 0#w then unknown 0#w
  else ofKnown (lhs.val % rhs.val)

inductive ComparePred where
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge | caseEq
  deriving DecidableEq, Repr

/-- Four-state comparison (`gfsim::compare<Predicate, W>`). -/
def compare (pred : ComparePred) (lhs rhs : FourState w) : FourState 1 :=
  match pred with
  | .caseEq =>
    ofKnown (if parityEquivalent lhs rhs then 1#1 else 0#1)
  | .eq =>
    let diff := ((lhs.val ^^^ rhs.val) &&& lhs.known &&& rhs.known) != 0#w
    if diff then ofKnown 0#1
    else if !lhs.isFullyKnown || !rhs.isFullyKnown then unknown 0#1
    else ofKnown 1#1
  | .ne =>
    let diff := ((lhs.val ^^^ rhs.val) &&& lhs.known &&& rhs.known) != 0#w
    if diff then ofKnown 1#1
    else if !lhs.isFullyKnown || !rhs.isFullyKnown then unknown 0#1
    else ofKnown 0#1
  | _ =>
    if !lhs.isFullyKnown || !rhs.isFullyKnown then unknown 0#1
    else
      let res : Bool :=
        match pred with
        | .ult => BitVec.ult lhs.val rhs.val
        | .ule => BitVec.ule lhs.val rhs.val
        | .ugt => BitVec.ult rhs.val lhs.val
        | .uge => BitVec.ule rhs.val lhs.val
        | .slt => BitVec.slt lhs.val rhs.val
        | .sle => BitVec.sle lhs.val rhs.val
        | .sgt => BitVec.slt rhs.val lhs.val
        | .sge => BitVec.sle rhs.val lhs.val
        | _    => false
      ofKnown (if res then 1#1 else 0#1)

/-- Four-state multiplexer (`gfsim::select`): merges agreeing bits on X/Z condition. -/
def select (cond : FourState 1) (whenTrue whenFalse : FourState w) : FourState w :=
  if cond.isFullyKnown then
    if cond.val == 1#1 then whenTrue else whenFalse
  else
    let commonKnown := whenTrue.known &&& whenFalse.known &&& ~~~(whenTrue.val ^^^ whenFalse.val)
    let commonZ := whenTrue.z &&& whenFalse.z
    { val := whenTrue.val
    , known := commonKnown
    , z := commonZ
    , inv := by
        apply bitvec_subset_disjoint whenTrue.inv
        · intro i h
          dsimp only [commonKnown] at h
          simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h
          exact h.1.1
        · intro i h
          dsimp only [commonZ] at h
          simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h
          exact h.1 }

theorem select_ofKnown_true (whenTrue whenFalse : FourState w) :
    select (ofKnown 1#1) whenTrue whenFalse = whenTrue := rfl

theorem select_ofKnown_false (whenTrue whenFalse : FourState w) :
    select (ofKnown 0#1) whenTrue whenFalse = whenFalse := rfl

/-- Key X-isolation lemma: a known-false condition completely masks any X/Z in `whenTrue`. -/
theorem select_masks_unknown_branch (uninitBranch otherInitBranch fallback : FourState w) :
    ParityEq
      (select (ofKnown 0#1) uninitBranch fallback)
      (select (ofKnown 0#1) otherInitBranch fallback) := by
  simp only [select_ofKnown_false]
  exact ParityEq.refl fallback

theorem select_known_bool_congr (b : Bool)
    {t1 t2 f1 f2 : FourState w}
    (ht : b = true → ParityEq t1 t2)
    (hf : b = false → ParityEq f1 f2) :
    ParityEq
      (select (ofKnown (if b then 1#1 else 0#1)) t1 f1)
      (select (ofKnown (if b then 1#1 else 0#1)) t2 f2) := by
  cases b with
  | true =>
    simp only [ ↓reduceIte, select_ofKnown_true]
    exact ht rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, select_ofKnown_false]
    exact hf rfl

/-- Zero-extend (`gfsim::zero_extend<Out, In>`): padded high bits are known 0s. -/
def zeroExtend (outW : Nat) (x : FourState inW) : FourState outW :=
  let inputMask := BitVec.zeroExtend outW (BitVec.allOnes inW)
  fromDisjointMasks
    (BitVec.zeroExtend outW x.val)
    (BitVec.zeroExtend outW x.known ||| ~~~inputMask)
    (BitVec.zeroExtend outW x.z)

/-- Truncate (`gfsim::truncate<Out, In>`). -/
def truncate (outW : Nat) (x : FourState inW) : FourState outW :=
  fromDisjointMasks
    (BitVec.truncate outW x.val)
    (BitVec.truncate outW x.known)
    (BitVec.truncate outW x.z)

/-- Sign-extend (`gfsim::sign_extend<Out, In>`). -/
def signExtend (outW : Nat) (x : FourState inW) : FourState outW :=
  fromDisjointMasks
    (BitVec.signExtend outW x.val)
    (BitVec.signExtend outW x.known)
    (BitVec.signExtend outW x.z)

/-- Slice extract (`gfsim::extract<Out, In>`). -/
def extract (outW : Nat) (x : FourState inW) (low : Nat) : FourState outW :=
  if outW > inW || low > inW - outW then
    unknown 0#outW
  else
    fromDisjointMasks
      (BitVec.extractLsb' low outW x.val)
      (BitVec.extractLsb' low outW x.known)
      (BitVec.extractLsb' low outW x.z)

/-- Concatenation (`gfsim::concat<High, Low>`): MSB first. -/
def concat (high : FourState hiW) (low : FourState loW) : FourState (hiW + loW) :=
  fromDisjointMasks
    (BitVec.append high.val low.val)
    (BitVec.append high.known low.known)
    (BitVec.append high.z low.z)

/-- Saturating shift count (`gfsim::boundedShift<W, AmountWidth>`). -/
def boundedShift (w : Nat) (amt : BitVec aw) : Nat :=
  min w amt.toNat

/-- Four-state logical left shift (`gfsim::shl`): vacated low bits become known 0s. -/
def shl (x : FourState w) (amount : FourState aw) : FourState w :=
  if !amount.isFullyKnown then unknown 0#w
  else
    let cnt := boundedShift w amount.val
    let fill := ~~~((BitVec.allOnes w) <<< cnt)
    fromDisjointMasks
      (x.val <<< cnt)
      ((x.known <<< cnt) ||| fill)
      (x.z <<< cnt)

/-- Four-state logical right shift (`gfsim::lshr`): vacated high bits become known 0s. -/
def lshr (x : FourState w) (amount : FourState aw) : FourState w :=
  if !amount.isFullyKnown then unknown 0#w
  else
    let cnt := boundedShift w amount.val
    let fill := ~~~((BitVec.allOnes w) >>> cnt)
    fromDisjointMasks
      (x.val >>> cnt)
      ((x.known >>> cnt) ||| fill)
      (x.z >>> cnt)

/-- Four-state arithmetic right shift (`gfsim::ashr`): sign bit (including X/Z) replicates. -/
def ashr (x : FourState w) (amount : FourState aw) : FourState w :=
  if !amount.isFullyKnown then unknown 0#w
  else
    let cnt := boundedShift w amount.val
    fromDisjointMasks
      (BitVec.sshiftRight x.val cnt)
      (BitVec.sshiftRight x.known cnt)
      (BitVec.sshiftRight x.z cnt)

end FourState
end PycHwModel
