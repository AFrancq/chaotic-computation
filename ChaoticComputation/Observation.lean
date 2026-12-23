import ChaoticComputation.Semantics.Interpretation

/-- An observer's reading of the machine at one moment. -/
structure Observer (R α : Type) where
  /-- `Describes p A`: the observer reads the path `p` (nodes in order) as `A`.
  A path may have several descriptions, or none. -/
  Describes : List R → Formula α → Prop
  /-- `ExclusionOf B A`: the observer reads `B` as excluding `A`. -/
  ExclusionOf : Formula α → Formula α → Prop
  /-- Exclusion comes from things that are actually active, so a negation
  (which is a reading, not an activity) never excludes anything itself. -/
  not_never_excludes : ∀ C A : Formula α, ¬ ExclusionOf (.not C) A

/-- `A` is present directly: some active path is described as `A`. -/
def Observer.direct {R α : Type} (o : Observer R α) (active : List R → Prop)
    (A : Formula α) : Prop :=
  ∃ p, active p ∧ o.Describes p A

/-- What the observer reads as present. -/
def Observer.present {R α : Type} (o : Observer R α) (active : List R → Prop) :
    Formula α → Prop
  | .not A => ∃ B, o.direct active B ∧ o.ExclusionOf B A
  | A => o.direct active A

/-- The snapshot an observer reads from the machine, given which paths are active. -/
def Observer.snapshot {R α : Type} (o : Observer R α) (active : List R → Prop) :
    Situation α where
  present := o.present active
  excludes := o.ExclusionOf
  present_not := by
    intro A
    constructor
    · rintro ⟨B, hB, hE⟩
      refine ⟨B, ?_, hE⟩
      cases B with
      | not C => exact absurd hE (o.not_never_excludes C A)
      | _ => exact hB
    · rintro ⟨B, hB, hE⟩
      refine ⟨B, ?_, hE⟩
      cases B with
      | not C => exact absurd hE (o.not_never_excludes C A)
      | _ => exact hB
