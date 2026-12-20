import ChaoticComputation.Syntax.Formula

/-!
# Proof rules

`Derives E Γ A` means: from exactly the assumptions in the list `Γ`, used once
each and in order, the machine *could* come to form `A`. It describes what is
possible, not what is currently present.

Design decisions encoded here:

* **Lambek-style.** No rule copies an assumption (no contraction), throws one
  away (no weakening) or reorders them (no exchange). Dropping contraction is
  what blocks Curry's paradox.
* **L, not L\*.** Nothing can be derived from an empty list of assumptions
  (see `Derives.nothing_from_nothing`).
* **Negation by exclusion.** `E B A` means "B excludes A". "Not A" is formed
  when something that excludes A is present. Exclusion need not be mutual, and
  a thing may exclude itself. There is no rule for *using* "not A", and no rule
  lets a contradiction produce an unrelated statement.

Each connective has a building rule (ending in `I`) and, usually, a using rule
(ending in `E`).
-/

/-- `Derives E Γ A`: from the assumptions `Γ`, in order and each used once, `A`
can be formed, given that `E B A` says when B excludes A. -/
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

/-- Modus ponens for `impR`: the if-then first, then its condition on the right. -/
theorem Derives.mp {α : Type} {E : Formula α → Formula α → Prop} (A B : Formula α) :
    Derives E [.impR A B, A] B := by
  apply Derives.impRE (Γ := [.impR A B]) (Δ := [A])
  · exact Derives.ax (.impR A B)
  · exact Derives.ax A

/-- Modus ponens for `impL`: the condition first, on the left. -/
theorem Derives.mpL {α : Type} {E : Formula α → Formula α → Prop} (A B : Formula α) :
    Derives E [A, .impL A B] B := by
  apply Derives.impLE (Γ := [.impL A B]) (Δ := [A])
  · exact Derives.ax A
  · exact Derives.ax (.impL A B)

/-- One `A` is enough to offer "A or A, you pick", because only one side is
ever taken. Compare `prod A A`, which needs two copies and cannot be formed
from a single `A`. -/
theorem Derives.choice_dup {α : Type} {E : Formula α → Formula α → Prop} (A : Formula α) :
    Derives E [A] (.choice A A) :=
  Derives.choiceI (Derives.ax A) (Derives.ax A)

/-- Two assumptions side by side form "A then B, together". -/
theorem Derives.pair {α : Type} {E : Formula α → Formula α → Prop} (A B : Formula α) :
    Derives E [A, B] (.prod A B) :=
  Derives.prodI (Γ := [A]) (Δ := [B]) (Derives.ax A) (Derives.ax B)

/-- If `B` excludes `A`, then `B` alone forms "not A". -/
theorem Derives.not_of_excluder {α : Type} {E : Formula α → Formula α → Prop}
    (A B : Formula α) (h : E B A) : Derives E [B] (.not A) :=
  Derives.notI h (Derives.ax B)

/-- Chaining two if-thens. The order of assumptions matters: the outer if-then
comes first, then the inner one, then its condition. -/
theorem Derives.chain {α : Type} {E : Formula α → Formula α → Prop} (A B C : Formula α) :
    Derives E [.impR B C, .impR A B, A] C :=
  Derives.impRE (Γ := [.impR B C]) (Δ := [.impR A B, A])
    (Derives.ax (.impR B C)) (Derives.mp A B)

/-- Taking the left option of a choice. -/
theorem Derives.choice_left {α : Type} {E : Formula α → Formula α → Prop} (A B : Formula α) :
    Derives E [.choice A B] A :=
  Derives.choiceE1 (Derives.ax (.choice A B))

/-- Having `A` is enough for "A or B, not your pick". -/
theorem Derives.plus_left {α : Type} {E : Formula α → Formula α → Prop} (A B : Formula α) :
    Derives E [A] (.plus A B) :=
  Derives.plusI1 (Derives.ax A)

/-- Every derivation uses at least one assumption. This is the L choice, proved
by induction over derivations: each rule either starts from one assumption,
keeps its premise's assumptions, joins non-empty lists, or (for the if-then
building rules) explicitly requires what is left to be non-empty. -/
theorem Derives.nonempty {α : Type} {E : Formula α → Formula α → Prop}
    {Γ : List (Formula α)} {A : Formula α} (h : Derives E Γ A) : Γ ≠ [] := by
  induction h with
  | ax A => simp
  | impRI hΓ _ _ => exact hΓ
  | impRE _ _ ih₁ _ => simp [ih₁]
  | impLI hΓ _ _ => exact hΓ
  | impLE _ _ ih₁ _ => simp [ih₁]
  | prodI _ _ ih₁ _ => simp [ih₁]
  | prodE _ _ ih₁ _ => simp [ih₁]
  | choiceI _ _ ih₁ _ => exact ih₁
  | choiceE1 _ ih => exact ih
  | choiceE2 _ ih => exact ih
  | plusI1 _ ih => exact ih
  | plusI2 _ ih => exact ih
  | plusE _ _ _ ih₁ _ _ => simp [ih₁]
  | notI _ _ ih => exact ih

/-- Nothing can be formed from nothing. -/
theorem Derives.nothing_from_nothing {α : Type} {E : Formula α → Formula α → Prop}
    (A : Formula α) : ¬ Derives E [] A :=
  fun h => h.nonempty rfl
