import ChaoticComputation.Dynamics.Magnitude

inductive Kind where
  | excitatory
  | inhibitory
  deriving Repr, DecidableEq

structure Connection (R T M : Type) [Magnitude T] [Magnitude M] where
  source : R
  target : R
  sign : Kind
  exception : Bool
  strength : M
  plasticity : Plasticity T M

structure Network (R T M : Type) [Magnitude T] [Magnitude M] where
  kind : R → Kind
  connections : List (Connection R T M)

def Network.FollowsDale {R T M : Type} [Magnitude T] [Magnitude M]
    (n : Network R T M) : Prop :=
  ∀ c ∈ n.connections, c.sign = n.kind c.source ∨ c.exception = true
