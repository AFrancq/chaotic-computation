/-!
# Formulas

The statements of the logic, as trees. A formula is only shape: it has no
meaning until the interpretation reads it (`Semantics/Interpretation.lean`).

Atoms are a blank type `α`, so nothing is assumed about what basic statements
are (not even that they are countable).

Because assumptions are resources that are used exactly once and kept in order
(a Lambek-style logic), "and" and "or" split into several connectives, and
"if-then" splits into two, depending on which side its condition comes from.
-/

/-- Statements built from atoms of type `α`. -/
inductive Formula (α : Type) where
  /-- A basic statement. -/
  | atom : α → Formula α
  /-- "Not A": something that excludes A is present. -/
  | not : Formula α → Formula α
  /-- "A then B, together": both held at once, side by side, in that order. -/
  | prod : Formula α → Formula α → Formula α
  /-- "A or B, you pick": both on offer, only one can be taken. -/
  | choice : Formula α → Formula α → Formula α
  /-- "A or B, not your pick": one of them, and you must handle either. -/
  | plus : Formula α → Formula α → Formula α
  /-- "If A then B", where A must be supplied on the right. -/
  | impR : Formula α → Formula α → Formula α
  /-- "If A then B", where A must be supplied on the left. -/
  | impL : Formula α → Formula α → Formula α
  deriving Repr, DecidableEq
