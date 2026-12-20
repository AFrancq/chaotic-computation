import ChaoticComputation.Syntax.Proof
import ChaoticComputation.Semantics.Interpretation

structure Dynamics (α : Type) where
  Reach : Situation α → Situation α → Prop
  refl : ∀ s, Reach s s
  trans : ∀ s t u, Reach s t → Reach t u → Reach s u

def Sound {α : Type} (E : Formula α → Formula α → Prop) (D : Dynamics α) : Prop :=
  ∀ (Γ : List (Formula α)) (A : Formula α), Derives E Γ A →
    ∀ s : Situation α, s.excludes = E → (∀ B ∈ Γ, s.present B) →
      ∃ t, D.Reach s t ∧ t.present A
