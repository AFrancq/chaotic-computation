import ChaoticComputation.Syntax.Proof
import ChaoticComputation.Semantics.Interpretation

/-!
# Soundness, as a specification for the machine

`Derives` says what *could* be formed. A snapshot says what *is* present. A
`Dynamics` says which snapshots can lead to which. `Sound` ties them together:
whatever the logic can form from some assumptions, the machine can actually
come to have present whenever those assumptions are present.

`Sound` is a target, not a theorem. The eventual network dynamics should be
proved `Sound`. Each proof rule then becomes a demand on the network, e.g.
`prodI` needs co-present things to be able to form a whole (growth), and
`prodE` needs a whole to be able to evoke its parts (pattern completion).

Caveat: `Sound` only checks that the assumptions are present, not their order.
-/

/-- Which snapshots can lead to which. -/
structure Dynamics (α : Type) where
  Reach : Situation α → Situation α → Prop
  /-- Doing nothing is allowed. -/
  refl : ∀ s, Reach s s
  /-- Two changes in a row are a change. -/
  trans : ∀ s t u, Reach s t → Reach t u → Reach s u

/-- Everything the logic can form, the machine can come to have present. -/
def Sound {α : Type} (E : Formula α → Formula α → Prop) (D : Dynamics α) : Prop :=
  ∀ (Γ : List (Formula α)) (A : Formula α), Derives E Γ A →
    ∀ s : Situation α, s.excludes = E → (∀ B ∈ Γ, s.present B) →
      ∃ t, D.Reach s t ∧ t.present A

/-! ## Soundness alone is too weak -/

/-- A machine where anything can lead to anything. -/
def Dynamics.anything (α : Type) : Dynamics α where
  Reach := fun _ _ => True
  refl := fun _ => trivial
  trans := fun _ _ _ _ _ => trivial

/-- The snapshot where everything is present and everything excludes everything. -/
def Situation.full (α : Type) : Situation α where
  present := fun _ => True
  excludes := fun _ _ => True
  present_not := fun A => ⟨fun _ => ⟨A, trivial, trivial⟩, fun _ => trivial⟩

/-- The anything-goes machine is technically sound, which shows soundness
cannot be the only requirement. What stops a real machine from reaching
everything is its network: connections, strengths and resources. -/
theorem anything_sound {α : Type} (E : Formula α → Formula α → Prop) :
    Sound E (Dynamics.anything α) := by
  unfold Sound
  intro Γ A _ s _ _
  exact ⟨Situation.full α, trivial, trivial⟩
