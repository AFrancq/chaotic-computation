import ChaoticComputation.Dynamics.Magnitude

/-!
# The network

Rules are nodes (a blank type `R` for now), and strengths live on connections
between them. Nothing is classified: there are no excitatory, inhibitory or
modulatory "kinds". Each connection carries all three magnitudes, so a
connection can be mostly one, a mix, or strongly both excitatory and
inhibitory (as with co-release). Modulators are just nodes whose outgoing
connections are mostly modulatory, the way serotonin comes from ordinary
neurons that broadcast it widely. Dale's principle becomes a pattern you can measure in a network,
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

/-- A connection from one node to another, with three separate strengths:
excitatory (pushes activity), inhibitory (marks conflict), and modulatory (tunes
how the target responds and learns, like serotonin), each with its own fading. A
connection can carry any mix of the three; nothing is classified. -/
structure Connection (R T M : Type) [Magnitude T] [Magnitude M] where
  source : R
  target : R
  excite : M
  inhibit : M
  modulate : M
  /-- How established the connection is. A newborn connection starts at zero,
  meaning it isn't part of the mind yet; use raises it, and since fading never
  reaches zero, anything that has been used can only fade, never be deleted. -/
  maturity : M
  excitePlasticity : Plasticity T M
  inhibitPlasticity : Plasticity T M
  modulatePlasticity : Plasticity T M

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

/-! ## Paths

Meaning belongs to paths: activation travelling through nodes, in order. A path
can only follow real connections with excitatory strength, so it is always
something the machine actually built. Paths may revisit nodes, which is how
loops (and the liar) appear. The order of a path is the machine's experienced
time. -/

/-- Activation can pass from `a` to `b`: a connection with real excitatory
strength. -/
def Network.Linked {R T M : Type} [Magnitude T] [Magnitude M]
    (n : Network R T M) (a b : R) : Prop :=
  ∃ c ∈ n.connections, c.source = a ∧ c.target = b ∧ (Magnitude.zero : M) < c.excite

/-- A path: nodes in order, each linked to the next. -/
inductive Network.IsPath {R T M : Type} [Magnitude T] [Magnitude M]
    (n : Network R T M) : List R → Prop where
  | single (r : R) : n.IsPath [r]
  | step {a b : R} {rest : List R} :
      n.Linked a b → n.IsPath (b :: rest) → n.IsPath (a :: b :: rest)

/-- A path whose nodes are all active. -/
def Network.ActivePath {R T M : Type} [Magnitude T] [Magnitude M]
    (n : Network R T M) (active : Activity R) (p : List R) : Prop :=
  n.IsPath p ∧ ∀ r ∈ p, active r

/-- Path `q` inhibits path `p`: some node along `q` inhibits some node of `p`.
Inhibition is a contributor all along a path (as with interneurons, feedforward
inhibition and branching axons), not something saved for its end. It is still
paid for: a node can only inhibit once activation has reached it, which is why
`PathBoth` requires the inhibiting path to be active. -/
def Network.PathInhibits {R T M : Type} [Magnitude T] [Magnitude M]
    (n : Network R T M) (q p : List R) : Prop :=
  ∃ s r, s ∈ q ∧ r ∈ p ∧
    ∃ c ∈ n.connections, c.source = s ∧ c.target = r ∧ (Magnitude.zero : M) < c.inhibit

/-- The machine's "both" for a path: the path is active while an active path
inhibits it, at the same moment. -/
def Network.PathBoth {R T M : Type} [Magnitude T] [Magnitude M]
    (n : Network R T M) (active : Activity R) (p : List R) : Prop :=
  n.ActivePath active p ∧ ∃ q, n.ActivePath active q ∧ n.PathInhibits q p

/-- A node in a both state is a one-node path in a both state: node-level
"both" is the simplest case of path-level "both". -/
theorem Network.pathBoth_of_both {R T M : Type} [Magnitude T] [Magnitude M]
    (n : Network R T M) (active : Activity R) {r : R} (h : n.Both active r) :
    n.PathBoth active [r] := by
  obtain ⟨hr, c, hc, ht, hs, hi⟩ := h
  refine ⟨⟨.single r, ?_⟩, [c.source], ⟨.single _, ?_⟩, ?_⟩
  · intro x hx
    simp at hx
    rw [hx]; exact hr
  · intro x hx
    simp at hx
    rw [hx]; exact hs
  · exact ⟨c.source, r, by simp, by simp, c, hc, rfl, ht, hi⟩
