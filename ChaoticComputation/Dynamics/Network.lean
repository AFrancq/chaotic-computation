import ChaoticComputation.Dynamics.Magnitude

/-!
# The network

Rules are nodes (a blank type `R` for now), and strengths live on connections
between them. Nothing is classified: there are no excitatory or inhibitory
"kinds". Each connection carries an excitatory and an inhibitory magnitude, so
a connection can be mostly one, mostly the other, or strongly both (as with
co-release). Dale's principle becomes a pattern you can measure in a network,
not a rule it must obey.

Nothing here is deleted by normal learning; forgetting is decay and
overwriting.

-/

/-- A connection from one rule to another, with separate excitatory and
inhibitory strengths, each with its own plasticity. -/
structure Connection (R T M : Type) [Magnitude T] [Magnitude M] where
  source : R
  target : R
  excite : M
  inhibit : M
  excitePlasticity : Plasticity T M
  inhibitPlasticity : Plasticity T M

/-- A network is its connections. -/
structure Network (R T M : Type) [Magnitude T] [Magnitude M] where
  connections : List (Connection R T M)
