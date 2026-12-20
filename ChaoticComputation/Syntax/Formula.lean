inductive Formula (α : Type) where
  | atom : α → Formula α
  | not : Formula α → Formula α
  | prod : Formula α → Formula α → Formula α   -- together, in order
  | choice : Formula α → Formula α → Formula α   -- choice: either, you pick
  | plus : Formula α → Formula α → Formula α   -- one of them, not your pick
  | impR : Formula α → Formula α → Formula α   -- "if A then B", A goes on the Right
  | impL : Formula α → Formula α → Formula α   -- "if A then B", A goes on the Left
  deriving Repr, DecidableEq
