import ChaoticComputation.Syntax.Formula

inductive Derives {α : Type} : List (Formula α) → Formula α → Prop where
  | ax (A : Formula α) : Derives [A] A
  | impRI {Γ : List (Formula α)} {A B : Formula α} :
      Γ ≠ [] → Derives (Γ ++ [A]) B → Derives Γ (.impR A B)
  | impLI {Γ : List (Formula α)} {A B : Formula α} :
      Γ ≠ [] → Derives (A :: Γ) B → Derives Γ (.impL A B)
  | impRE {Γ Δ : List (Formula α)} {A B : Formula α} :
    Derives Γ (.impR A B) → Derives Δ A → Derives (Γ ++ Δ) B
  | impLE {Γ Δ : List (Formula α)} {A B : Formula α} :
    Derives Δ A → Derives Γ (.impL A B) → Derives (Δ ++ Γ) B

theorem Derives.mp {α : Type} (A B : Formula α) : Derives [.impR A B, A] B := by
  apply Derives.impRE (Γ := [.impR A B]) (Δ := [A])
  · exact Derives.ax (.impR A B)
  · exact Derives.ax A

theorem Derives.mpL {α : Type} (A B : Formula α) : Derives [A, .impL A B] B := by
  apply Derives.impLE (Γ := [.impL A B]) (Δ := [A])
  · exact Derives.ax A
  · exact Derives.ax (.impL A B)
