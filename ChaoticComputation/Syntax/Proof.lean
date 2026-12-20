import ChaoticComputation.Syntax.Formula

inductive Derives {α : Type} (E : Formula α → Formula α → Prop) :
    List (Formula α) → Formula α → Prop where
  -- an assumption proves itself
  | ax (A : Formula α) : Derives E [A] A
  -- if-then, A goes on the right
  | impRI {Γ : List (Formula α)} {A B : Formula α} :
      Γ ≠ [] → Derives E (Γ ++ [A]) B → Derives E Γ (.impR A B)
  | impRE {Γ Δ : List (Formula α)} {A B : Formula α} :
      Derives E Γ (.impR A B) → Derives E Δ A → Derives E (Γ ++ Δ) B
  -- if-then, A goes on the left
  | impLI {Γ : List (Formula α)} {A B : Formula α} :
      Γ ≠ [] → Derives E (A :: Γ) B → Derives E Γ (.impL A B)
  | impLE {Γ Δ : List (Formula α)} {A B : Formula α} :
      Derives E Δ A → Derives E Γ (.impL A B) → Derives E (Δ ++ Γ) B
  -- together, in order
  | prodI {Γ Δ : List (Formula α)} {A B : Formula α} :
      Derives E Γ A → Derives E Δ B → Derives E (Γ ++ Δ) (.prod A B)
  | prodE {Γ₁ Γ₂ Δ : List (Formula α)} {A B C : Formula α} :
      Derives E Δ (.prod A B) → Derives E (Γ₁ ++ [A, B] ++ Γ₂) C →
      Derives E (Γ₁ ++ Δ ++ Γ₂) C
  -- choice: either one, you pick
  | choiceI {Γ : List (Formula α)} {A B : Formula α} :
      Derives E Γ A → Derives E Γ B → Derives E Γ (.choice A B)
  | choiceE1 {Γ : List (Formula α)} {A B : Formula α} :
      Derives E Γ (.choice A B) → Derives E Γ A
  | choiceE2 {Γ : List (Formula α)} {A B : Formula α} :
      Derives E Γ (.choice A B) → Derives E Γ B
  -- one of them, not your pick
  | plusI1 {Γ : List (Formula α)} {A B : Formula α} :
      Derives E Γ A → Derives E Γ (.plus A B)
  | plusI2 {Γ : List (Formula α)} {A B : Formula α} :
      Derives E Γ B → Derives E Γ (.plus A B)
  | plusE {Γ₁ Γ₂ Δ : List (Formula α)} {A B C : Formula α} :
      Derives E Δ (.plus A B) →
      Derives E (Γ₁ ++ [A] ++ Γ₂) C → Derives E (Γ₁ ++ [B] ++ Γ₂) C →
      Derives E (Γ₁ ++ Δ ++ Γ₂) C
  -- not: something that excludes A is present
  | notI {Γ : List (Formula α)} {A B : Formula α} :
      E B A → Derives E Γ B → Derives E Γ (.not A)

theorem Derives.mp {α : Type} {E : Formula α → Formula α → Prop} (A B : Formula α) :
    Derives E [.impR A B, A] B := by
  apply Derives.impRE (Γ := [.impR A B]) (Δ := [A])
  · exact Derives.ax (.impR A B)
  · exact Derives.ax A

theorem Derives.mpL {α : Type} {E : Formula α → Formula α → Prop} (A B : Formula α) :
    Derives E [A, .impL A B] B := by
  apply Derives.impLE (Γ := [.impL A B]) (Δ := [A])
  · exact Derives.ax A
  · exact Derives.ax (.impL A B)

theorem Derives.choice_dup {α : Type} {E : Formula α → Formula α → Prop} (A : Formula α) :
    Derives E [A] (.choice A A) :=
  Derives.choiceI (Derives.ax A) (Derives.ax A)

theorem Derives.pair {α : Type} {E : Formula α → Formula α → Prop} (A B : Formula α) :
    Derives E [A, B] (.prod A B) :=
  Derives.prodI (Γ := [A]) (Δ := [B]) (Derives.ax A) (Derives.ax B)

theorem Derives.not_of_excluder {α : Type} {E : Formula α → Formula α → Prop}
    (A B : Formula α) (h : E B A) : Derives E [B] (.not A) :=
  Derives.notI h (Derives.ax B)
