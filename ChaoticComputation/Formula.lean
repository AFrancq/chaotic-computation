import ChaoticComputation.Tribool

inductive Formula (α : Type) where
  | atom : α → Formula α
  | not : Formula α → Formula α
  | and : Formula α → Formula α → Formula α
  | or : Formula α → Formula α → Formula α
  | imp : Formula α → Formula α → Formula α
  deriving Repr, DecidableEq

def Formula.eval {α : Type} (v : α → Tribool) : Formula α → Tribool
  | .atom α => v α
  | .not p => (p.eval v).not
  | .and p q => (p.eval v).and (q.eval v)
  | .or p q => (p.eval v).or (q.eval v)
  | .imp p q => (p.eval v).not.or (q.eval v)
