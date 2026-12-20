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
  -- together
  | prodI {Γ Δ : List (Formula α)} {A B : Formula α} :
      Derives Γ A → Derives Δ B → Derives (Γ ++ Δ) (.prod A B)
  | prodE {Γ₁ Γ₂ Δ : List (Formula α)} {A B C : Formula α} :
      Derives Δ (.prod A B) → Derives (Γ₁ ++ [A, B] ++ Γ₂) C →
      Derives (Γ₁ ++ Δ ++ Γ₂) C
  -- choice
  | choiceI {Γ : List (Formula α)} {A B : Formula α} :
      Derives Γ A → Derives Γ B → Derives Γ (.choice A B)
  | choiceE1 {Γ : List (Formula α)} {A B : Formula α} :
      Derives Γ (.choice A B) → Derives Γ A
  | choiceE2 {Γ : List (Formula α)} {A B : Formula α} :
      Derives Γ (.choice A B) → Derives Γ B
  -- not your pick
  | plusI1 {Γ : List (Formula α)} {A B : Formula α} :
      Derives Γ A → Derives Γ (.plus A B)
  | plusI2 {Γ : List (Formula α)} {A B : Formula α} :
      Derives Γ B → Derives Γ (.plus A B)
  | plusE {Γ₁ Γ₂ Δ : List (Formula α)} {A B C : Formula α} :
      Derives Δ (.plus A B) →
      Derives (Γ₁ ++ [A] ++ Γ₂) C → Derives (Γ₁ ++ [B] ++ Γ₂) C →
      Derives (Γ₁ ++ Δ ++ Γ₂) C

theorem Derives.mp {α : Type} (A B : Formula α) : Derives [.impR A B, A] B := by
  apply Derives.impRE (Γ := [.impR A B]) (Δ := [A])
  · exact Derives.ax (.impR A B)
  · exact Derives.ax A

theorem Derives.mpL {α : Type} (A B : Formula α) : Derives [A, .impL A B] B := by
  apply Derives.impLE (Γ := [.impL A B]) (Δ := [A])
  · exact Derives.ax A
  · exact Derives.ax (.impL A B)
