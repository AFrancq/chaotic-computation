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

"Both" is a fact about the machine itself, not a reading: a node is in a
`Both` state when it is active while an active node is inhibiting it, at the
same moment. Nobody has to look for this to be true.

Experienced time is not a number here. It is the order of activity: which
nodes and paths ran, in what sequence. Only external (physical) time is a
`Magnitude`.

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

/-- The machine at one moment: which nodes are active. (Paths come with the
online step.) -/
abbrev Activity (R : Type) := R → Prop

/-- Some active node is inhibiting `r` through a connection with real
inhibitory strength. -/
def Network.Inhibited {R T M : Type} [Magnitude T] [Magnitude M]
    (n : Network R T M) (active : Activity R) (r : R) : Prop :=
  ∃ c ∈ n.connections, c.target = r ∧ active c.source ∧
    (Magnitude.zero : M) < c.inhibit

/-- The machine's own "both": `r` is active while being inhibited by
something active, at the same moment. -/
def Network.Both {R T M : Type} [Magnitude T] [Magnitude M]
    (n : Network R T M) (active : Activity R) (r : R) : Prop :=
  active r ∧ n.Inhibited active r
