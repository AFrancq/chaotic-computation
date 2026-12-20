import ChaoticComputation.Dynamics.Magnitude

inductive Kind where
  | excitatory
  | inhibitory
  deriving Repr, DecidableEq

structure Connection (R M : Type) [Magnitude M] where
  source : R
  target : R
  sign : Kind
  exception : Bool
  strength : M
  plasticity : Plasticity M

structure Network (R M : Type) [Magnitude M] where
  kind : R → Kind
  connections : List (Connection R M)

def Network.FollowsDale {R M : Type} [Magnitude M] (n : Network R M) : Prop :=
  ∀ c ∈ n.connections, c.sign = n.kind c.source ∨ c.exception = true
