inductive Formula (α : Type) where
  | atom : α → Formula α
  | not : Formula α → Formula α
  | and : Formula α → Formula α → Formula α
  | or : Formula α → Formula α → Formula α
  | imp : Formula α → Formula α → Formula α
  deriving Repr, DecidableEq
