import ChaoticComputation.Syntax.Formula

inductive Derives {α : Type} : List (Formula α) → Formula α → Prop where
  | ax (A : Formula α) : Derives [A] A
  | impI {Γ : List (Formula α)} {A B : Formula α} :
      Derives (A :: Γ) B → Derives Γ (.imp A B)
  | impE {Γ Δ : List (Formula α)} {A B : Formula α} :
      Derives Γ (.imp A B) → Derives Δ A → Derives (Γ ++ Δ) B

theorem Derives.imp_self {α : Type} (A : Formula α) : Derives [] (.imp A A) := by
  apply Derives.impI
  exact Derives.ax A
