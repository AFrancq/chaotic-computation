import ChaoticComputation.Syntax.Formula
import ChaoticComputation.Semantics.Tribool

structure Situation (α : Type) where
  present : Formula α → Prop
  excludes : Formula α → Formula α → Prop
  present_not : ∀ A : Formula α,
    present (.not A) ↔ ∃ B, present B ∧ excludes B A

def Situation.Excluded {α : Type} (s : Situation α) (A : Formula α) : Prop :=
  ∃ B, s.present B ∧ s.excludes B A

def Situation.InScope {α : Type} (s : Situation α) (A : Formula α) : Prop :=
  s.present A ∨ s.Excluded A

inductive Reads {α : Type} (s : Situation α) : Formula α → Tribool → Prop where
  | asTrue {A : Formula α} : s.present A → ¬ s.Excluded A → Reads s A .true
  | asFalse {A : Formula α} : ¬ s.present A → s.Excluded A → Reads s A .false
  | asBoth {A : Formula α} : s.present A → s.Excluded A → Reads s A .both

theorem Reads.inScope {α : Type} {s : Situation α} {A : Formula α} {v : Tribool}
    (h : Reads s A v) : s.InScope A := by
  cases h with
  | asTrue hp _ => exact Or.inl hp
  | asFalse _ he => exact Or.inr he
  | asBoth hp _ => exact Or.inl hp
