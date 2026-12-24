/-
  SPDX-License-Identifier: BSD-3-Clause
  PycHwModel.Refinement: Parameterized Guarded Stateful Rewrite Rule soundness
  framework with observable equivalence and handshake/ready non-degradation.
-/
import PycHwModel.FourState

namespace PycHwModel

/-- A synchronous single-clock hardware transition machine (`Structured GFIR`). -/
structure StepMachine (State Input Output : Type) where
  init    : State
  step    : State → Input → State
  observe : State → Input → Output
  ready   : State → Input → Bool

/-- Valid multi-cycle input trace under state-dependent precondition `InOk`. -/
inductive ValidTrace {S I O : Type} (M : StepMachine S I O)
    (InOk : S → I → Prop) : S → List I → Prop where
  | nil  (s : S) : ValidTrace M InOk s []
  | cons {s : S} {inp : I} {rest : List I} :
      InOk s inp →
      ValidTrace M InOk (M.step s inp) rest →
      ValidTrace M InOk s (inp :: rest)

/-- Run a `StepMachine` for a list of cycle inputs, collecting outputs. -/
def runObservations {S I O : Type} (M : StepMachine S I O) : S → List I → List O
  | _, [] => []
  | s, i :: rest => M.observe s i :: runObservations M (M.step s i) rest

/-- Run a `StepMachine` and check that `M₂.ready` never degrades `M₁.ready`. -/
def ReadyNonDegradingAlong {S₁ S₂ I O : Type}
    (M₁ : StepMachine S₁ I O) (M₂ : StepMachine S₂ I O) :
    S₁ → S₂ → List I → Prop
  | _, _, [] => True
  | s₁, s₂, i :: rest =>
      (M₁.ready s₁ i = true → M₂.ready s₂ i = true) ∧
      ReadyNonDegradingAlong M₁ M₂ (M₁.step s₁ i) (M₂.step s₂ i) rest

/-- Pointwise relational lift over multi-cycle output traces. -/
inductive ListRel {α : Type} (Rel : α → α → Prop) : List α → List α → Prop where
  | nil : ListRel Rel [] []
  | cons {x y : α} {xs ys : List α} :
      Rel x y → ListRel Rel xs ys → ListRel Rel (x :: xs) (y :: ys)

/--
  `GuardedStatefulRefines M₁ M₂ ObsEq Pre InOk R` packages the "Prove Once,
  Apply Everywhere" proof obligations for a parameterized stateful rewrite rule:
    1. `init_pre` : `M₁`'s reset state satisfies inductive invariant `Pre`.
    2. `init_rel` : Reset states of `M₁` and `M₂` satisfy simulation relation `R`.
    3. `step_pre` : `Pre` is inductive on `M₁` under input precondition `InOk`.
    4. `step_rel` : `R` is preserved across 1 clock step under `Pre` and `InOk`.
    5. `obs_eq`   : Under `Pre`, `InOk`, and `R`, outputs satisfy `ObsEq` (4-state `ParityEq`).
    6. `ready_ok` : Under `Pre`, `InOk`, and `R`, `M₂` never stalls when `M₁` is ready.
-/
structure GuardedStatefulRefines {S₁ S₂ I O : Type}
    (M₁ : StepMachine S₁ I O)
    (M₂ : StepMachine S₂ I O)
    (ObsEq : O → O → Prop)
    (Pre : S₁ → Prop)
    (InOk : S₁ → I → Prop)
    (R : S₁ → S₂ → Prop) : Prop where
  init_pre : Pre M₁.init
  init_rel : R M₁.init M₂.init
  step_pre : ∀ s₁ i, Pre s₁ → InOk s₁ i → Pre (M₁.step s₁ i)
  step_rel : ∀ s₁ s₂ i, Pre s₁ → InOk s₁ i → R s₁ s₂ → R (M₁.step s₁ i) (M₂.step s₂ i)
  obs_eq   : ∀ s₁ s₂ i, Pre s₁ → InOk s₁ i → R s₁ s₂ → ObsEq (M₁.observe s₁ i) (M₂.observe s₂ i)
  ready_ok : ∀ s₁ s₂ i, Pre s₁ → InOk s₁ i → R s₁ s₂ → M₁.ready s₁ i = true → M₂.ready s₂ i = true

namespace GuardedStatefulRefines

theorem step_induction {S₁ S₂ I O : Type}
    {M₁ : StepMachine S₁ I O} {M₂ : StepMachine S₂ I O}
    {ObsEq : O → O → Prop} {Pre : S₁ → Prop} {InOk : S₁ → I → Prop} {R : S₁ → S₂ → Prop}
    (href : GuardedStatefulRefines M₁ M₂ ObsEq Pre InOk R) :
    ∀ (trace : List I) (s₁ : S₁) (s₂ : S₂),
      Pre s₁ →
      R s₁ s₂ →
      ValidTrace M₁ InOk s₁ trace →
      ListRel ObsEq (runObservations M₁ s₁ trace) (runObservations M₂ s₂ trace) ∧
      ReadyNonDegradingAlong M₁ M₂ s₁ s₂ trace := by
  intro trace
  induction trace with
  | nil =>
    intro s₁ s₂ _ _ _
    exact ⟨ListRel.nil, trivial⟩
  | cons inp rest ih =>
    intro s₁ s₂ hpre hrel hvt
    cases hvt with
    | cons hin hrest =>
      have hpre' := href.step_pre s₁ inp hpre hin
      have hrel' := href.step_rel s₁ s₂ inp hpre hin hrel
      have hobs  := href.obs_eq s₁ s₂ inp hpre hin hrel
      have hrdy  := href.ready_ok s₁ s₂ inp hpre hin hrel
      have ⟨hlist, hrdy_rest⟩ := ih (M₁.step s₁ inp) (M₂.step s₂ inp) hpre' hrel' hrest
      exact ⟨ListRel.cons hobs hlist, ⟨hrdy, hrdy_rest⟩⟩

/--
  Master Multi-Cycle Soundness Theorem:
  Any finite cycle trace starting from reset that satisfies the single-circuit
  use-site precondition `InOk` produces 4-state equivalent outputs at every cycle
  and never degrades handshake readiness.
-/
theorem trace_sound {S₁ S₂ I O : Type}
    {M₁ : StepMachine S₁ I O} {M₂ : StepMachine S₂ I O}
    {ObsEq : O → O → Prop} {Pre : S₁ → Prop} {InOk : S₁ → I → Prop} {R : S₁ → S₂ → Prop}
    (href : GuardedStatefulRefines M₁ M₂ ObsEq Pre InOk R)
    (trace : List I)
    (hvalid : ValidTrace M₁ InOk M₁.init trace) :
    ListRel ObsEq (runObservations M₁ M₁.init trace) (runObservations M₂ M₂.init trace) ∧
    ReadyNonDegradingAlong M₁ M₂ M₁.init M₂.init trace :=
  href.step_induction trace M₁.init M₂.init href.init_pre href.init_rel hvalid

end GuardedStatefulRefines
end PycHwModel
