import chaotic_computation.tribool

inductive formula (α : Type) where
  | atom : α → formula α
  | not : formula α → formula α
  | and : formula α → formula α → formula α
  | or : formula α → formula α → formula α
  | imp : formula α → formula α → formula α
  deriving Repr, DecidableEq

def formula.eval {α : Type} (v : α → tribool) : formula α → tribool
  | .atom α => v α
  | .not p => (p.eval v).not
  | .and p q => (p.eval v).and (q.eval v)
  | .or p q => (p.eval v).or (q.eval v)
  | .imp p q => (p.eval v).not.or (q.eval v) --replace
