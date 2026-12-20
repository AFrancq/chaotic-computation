inductive Formula (α : Type) where
  | atom : α → Formula α
  | not : Formula α → Formula α
  | and : Formula α → Formula α → Formula α
  | or : Formula α → Formula α → Formula α
  | impR : Formula α → Formula α → Formula α   -- "if A then B", A goes on the Right
  | impL : Formula α → Formula α → Formula α   -- "if A then B", A goes on the Left
  deriving Repr, DecidableEq
