import ChaoticComputation.Dynamics.Magnitude

structure Connection (R T M : Type) [Magnitude T] [Magnitude M] where
  source : R
  target : R
  excite : M
  inhibit : M
  excitePlasticity : Plasticity T M
  inhibitPlasticity : Plasticity T M

structure Network (R T M : Type) [Magnitude T] [Magnitude M] where
  connections : List (Connection R T M)
