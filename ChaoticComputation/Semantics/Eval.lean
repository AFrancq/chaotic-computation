import ChaoticComputation.Syntax.Formula
import ChaoticComputation.Semantics.Tribool

def Formula.eval {α : Type} (v : α → Tribool) : Formula α → Tribool
  | .atom a => v a
  | .not p => (p.eval v).not
  | .prod p q => (p.eval v).and (q.eval v)
  | .choice p q => (p.eval v).and (q.eval v)
  | .plus p q => (p.eval v).or (q.eval v)
  | .impR p q => (p.eval v).not.or (q.eval v)
  | .impL p q => (p.eval v).not.or (q.eval v)
