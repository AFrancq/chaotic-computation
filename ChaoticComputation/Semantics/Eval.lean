import ChaoticComputation.Syntax.Formula
import ChaoticComputation.Semantics.Tribool

def Formula.eval {α : Type} (v : α → Tribool) : Formula α → Tribool
  | .atom a => v a
  | .not p => (p.eval v).not
  | .and p q => (p.eval v).and (q.eval v)
  | .or p q => (p.eval v).or (q.eval v)
  | .imp p q => (p.eval v).not.or (q.eval v)
