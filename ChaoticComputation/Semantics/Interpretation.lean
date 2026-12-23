import ChaoticComputation.Syntax.Formula
import ChaoticComputation.Semantics.Tribool

/-!
# Interpretation

A `Situation` is a snapshot in the language's terms: what is present (anything
active: inputs, beliefs, held contradictions) and what excludes what. The machine
never uses these labels; snapshots are built from it by a lens
(`Observation.lean`), and contradictions themselves live in the machine
(`Network.Both`), not in the reading.

From a snapshot, a statement `A` is read as:

* **true**: `A` is present, and nothing excluding it is present;
* **false**: `A` is not present, but something excluding it is;
* **both**: `A` is present, and something excluding it is present too;
* **no reading at all**: neither is present, so `A` is out of scope.

The last case is not a fourth value. The observer simply has nothing to say.

Compound statements are things in their own right. A compound is formed from
its parts, but once formed it can be present without them (like pattern
completion), so snapshots place no requirement linking a compound to its parts.
Negation is the exception: "not A" is present exactly when something excluding
`A` is present.
-/

/-- A snapshot of what is present and what excludes what. -/
structure Situation (α : Type) where
  /-- What is currently present (active). -/
  present : Formula α → Prop
  /-- `excludes B A`: `B` excludes `A`. Need not be mutual; may be reflexive. -/
  excludes : Formula α → Formula α → Prop
  /-- "Not A" is present exactly when something excluding `A` is present. -/
  present_not : ∀ A : Formula α,
    present (.not A) ↔ ∃ B, present B ∧ excludes B A

/-- Something present excludes `A`. -/
def Situation.Excluded {α : Type} (s : Situation α) (A : Formula α) : Prop :=
  ∃ B, s.present B ∧ s.excludes B A

/-- The observer can say something about `A`. -/
def Situation.InScope {α : Type} (s : Situation α) (A : Formula α) : Prop :=
  s.present A ∨ s.Excluded A

/-- `Reads s A v`: in snapshot `s`, statement `A` reads as `v`. This is a
relation rather than a function, so that out-of-scope statements can have no
reading at all. -/
inductive Reads {α : Type} (s : Situation α) : Formula α → Tribool → Prop where
  | asTrue {A : Formula α} : s.present A → ¬ s.Excluded A → Reads s A .true
  | asFalse {A : Formula α} : ¬ s.present A → s.Excluded A → Reads s A .false
  | asBoth {A : Formula α} : s.present A → s.Excluded A → Reads s A .both

/-! ## Basic facts about readings -/

/-- Anything with a reading is in scope. -/
theorem Reads.inScope {α : Type} {s : Situation α} {A : Formula α} {v : Tribool}
    (h : Reads s A v) : s.InScope A := by
  cases h with
  | asTrue hp _ => exact Or.inl hp
  | asFalse _ he => exact Or.inr he
  | asBoth hp _ => exact Or.inl hp

/-- Out of scope means no reading at all: there is no "neither" value. -/
theorem Reads.none_out_of_scope {α : Type} {s : Situation α} {A : Formula α}
    (h : ¬ s.InScope A) (v : Tribool) : ¬ Reads s A v :=
  fun r => h r.inScope

/-- A statement has at most one reading. -/
theorem Reads.unique {α : Type} {s : Situation α} {A : Formula α} {v w : Tribool}
    (hv : Reads s A v) (hw : Reads s A w) : v = w := by
  cases hv <;> cases hw <;> first | rfl | contradiction

/-- No neither: an in-scope statement can never be left without a reading. This
rules out a gap without claiming to compute which reading it gets, so it needs no
classical logic. -/
theorem Reads.no_gap {α : Type} {s : Situation α} {A : Formula α}
    (h : s.InScope A) : ¬ ∀ v, ¬ Reads s A v := by
  intro hnone
  cases h with
  | inl hp =>
    have hne : ¬ s.Excluded A := fun he => hnone .both (.asBoth hp he)
    exact hnone .true (.asTrue hp hne)
  | inr he =>
    have hnp : ¬ s.present A := fun hp => hnone .both (.asBoth hp he)
    exact hnone .false (.asFalse hnp he)

/-- If something excluding `A` is present, then "not A" is present. -/
theorem Situation.present_not_of_excluded {α : Type} (s : Situation α) {A : Formula α}
    (h : s.Excluded A) : s.present (.not A) :=
  (s.present_not A).mpr h

/-! ## Examples -/

/-- A snapshot where nothing excludes anything, and everything except
negations is present. -/
def Situation.noExclusion : Situation Unit where
  present := fun P => match P with
    | .not _ => False
    | _ => True
  excludes := fun _ _ => False
  present_not := fun _ => ⟨False.elim, fun ⟨_, _, h⟩ => h⟩

/-- "Not not A" is not the same as `A`: here `A` is present but "not not A" is
not. -/
theorem not_not_ne : ∃ s : Situation Unit,
    s.present (.atom ()) ∧ ¬ s.present (.not (.not (.atom ()))) :=
  ⟨Situation.noExclusion, trivial, id⟩

/-- A snapshot holding one self-excluding statement, `atom true` (a liar-like
statement), and nothing about `atom false`. -/
def Situation.liar : Situation Bool where
  present := fun P => P = .atom true ∨ P = .not (.atom true)
  excludes := fun B A => B = .atom true ∧ A = .atom true
  present_not := by
    intro A
    constructor
    · rintro (h | h)
      · cases h
      · cases h
        exact ⟨.atom true, Or.inl rfl, rfl, rfl⟩
    · rintro ⟨B, _, _, rfl⟩
      exact Or.inr rfl

/-- The contradiction is contained: the self-excluding statement reads as
`both`, while an unrelated statement stays out of scope. Nothing explodes. -/
theorem liar_contained :
    Reads Situation.liar (.atom true) .both ∧ ¬ Situation.liar.InScope (.atom false) := by
  constructor
  · exact .asBoth (Or.inl rfl) ⟨.atom true, Or.inl rfl, rfl, rfl⟩
  · rintro (h | ⟨B, _, _, h⟩)
    · rcases h with h | h <;> cases h
    · cases h
