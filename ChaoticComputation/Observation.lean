import ChaoticComputation.Dynamics.Network
import ChaoticComputation.Semantics.Interpretation

/-!
# The lens

A debugging lens for looking at the machine in the language's terms. The logic
does not live here, and contradictions do not come from here: "both" is a
fact about the machine (`Network.Both`). The lens only translates.

The lens is passive (looking never changes the machine) and tied down:

* it describes nodes, and never describes a node as a negation, because "not"
  is never an activity, only a reading;
* exclusion is never supplied freely: `B` excludes `A` only where a node
  described as `B` actually inhibits a node described as `A`.

The two theorems at the end say when the lens is faithful: it never hides a
contradiction the machine has, and, if each description picks out one node,
it never invents one the machine lacks. When several nodes share a description,
the lens *can* show a "both" that is not in the machine, which is exactly why
single-node descriptions are only a debugging tool. Meaning properly belongs
to paths, which come with the online step.
-/

/-- A lens: how nodes are described in the language. -/
structure Lens (R α : Type) where
  /-- `Describes r A`: the lens reads node `r` as `A`. A node may have several
  descriptions, or none. -/
  Describes : R → Formula α → Prop
  /-- No node is ever described as a negation. -/
  no_negation_nodes : ∀ (r : R) (C : Formula α), ¬ Describes r (.not C)

/-- Exclusion as read from the machine: a node described as `B` inhibits a
node described as `A`. -/
def Lens.excludesIn {R T M α : Type} [Magnitude T] [Magnitude M]
    (L : Lens R α) (n : Network R T M) (B A : Formula α) : Prop :=
  ∃ c ∈ n.connections, L.Describes c.source B ∧ L.Describes c.target A ∧
    (Magnitude.zero : M) < c.inhibit

/-- `A` is present directly: an active node is described as `A`. -/
def Lens.direct {R α : Type} (L : Lens R α) (active : Activity R) (A : Formula α) : Prop :=
  ∃ r, active r ∧ L.Describes r A

/-- What the lens shows as present. -/
def Lens.present {R T M α : Type} [Magnitude T] [Magnitude M]
    (L : Lens R α) (n : Network R T M) (active : Activity R) : Formula α → Prop
  | .not A => ∃ B, L.direct active B ∧ L.excludesIn n B A
  | A => L.direct active A

/-- The snapshot the lens shows. -/
def Lens.snapshot {R T M α : Type} [Magnitude T] [Magnitude M]
    (L : Lens R α) (n : Network R T M) (active : Activity R) : Situation α where
  present := L.present n active
  excludes := L.excludesIn n
  present_not := by
    intro A
    constructor
    · rintro ⟨B, hB, hE⟩
      refine ⟨B, ?_, hE⟩
      cases B with
      | not C =>
        obtain ⟨c, _, hs, _, _⟩ := hE
        exact absurd hs (L.no_negation_nodes _ C)
      | _ => exact hB
    · rintro ⟨B, hB, hE⟩
      refine ⟨B, ?_, hE⟩
      cases B with
      | not C =>
        obtain ⟨c, _, hs, _, _⟩ := hE
        exact absurd hs (L.no_negation_nodes _ C)
      | _ => exact hB

/-- Each description picks out at most one node. -/
def Lens.Unique {R α : Type} (L : Lens R α) : Prop :=
  ∀ (r s : R) (A : Formula α), L.Describes r A → L.Describes s A → r = s

/-- The lens never hides a contradiction: if the machine is in a `Both` state
at a node described as `A`, and whatever inhibits it has some description, the
lens shows `A` as both. -/
theorem Lens.shows_machine_both {R T M α : Type} [Magnitude T] [Magnitude M]
    (L : Lens R α) (n : Network R T M) (active : Activity R) {r : R} {A : Formula α}
    (hb : n.Both active r) (hA : L.Describes r A)
    (hsrc : ∀ c ∈ n.connections, c.target = r → ∃ B, L.Describes c.source B) :
    Reads (L.snapshot n active) A .both := by
  obtain ⟨hr, c, hc, ht, hs, hi⟩ := hb
  obtain ⟨B, hB⟩ := hsrc c hc ht
  have hA' : L.Describes c.target A := by rw [ht]; exact hA
  have hpB : L.present n active B := by
    cases B with
    | not C => exact absurd hB (L.no_negation_nodes _ C)
    | _ => exact ⟨c.source, hs, hB⟩
  apply Reads.asBoth
  · show L.present n active A
    cases A with
    | not C => exact absurd hA (L.no_negation_nodes _ C)
    | _ => exact ⟨r, hr, hA⟩
  · exact ⟨B, hpB, c, hc, hB, hA', hi⟩

/-- With one-to-one descriptions, the lens never invents a contradiction:
whenever it shows `A` as both, the machine really is in a `Both` state at the
node described as `A`. -/
theorem Lens.machine_both_of_shows {R T M α : Type} [Magnitude T] [Magnitude M]
    (L : Lens R α) (n : Network R T M) (active : Activity R) (hu : L.Unique)
    {A : Formula α} (h : Reads (L.snapshot n active) A .both) :
    ∃ r, L.Describes r A ∧ n.Both active r := by
  cases h with
  | asBoth hp he =>
    obtain ⟨B, hpB, c, hc, hsB, htA, hi⟩ := he
    have hpA : L.direct active A := by
      cases A with
      | not C => exact absurd htA (L.no_negation_nodes _ C)
      | _ => exact hp
    have hdB : L.direct active B := by
      cases B with
      | not C => exact absurd hsB (L.no_negation_nodes _ C)
      | _ => exact hpB
    obtain ⟨r, hr, hrA⟩ := hpA
    obtain ⟨s, hs, hsB'⟩ := hdB
    have e1 : c.target = r := hu _ _ _ htA hrA
    have e2 : c.source = s := hu _ _ _ hsB hsB'
    exact ⟨r, hrA, hr, c, hc, e1, e2 ▸ hs, hi⟩
