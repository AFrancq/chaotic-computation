import ChaoticComputation.Dynamics.Network

/-!
# The executor contract

The language says what can be formed. An **executor** is anything that actually
runs it, the way a database engine runs SQL. A brain, in a very theoretical
sense, would be one executor; a crude simulation could be another. This file
does not choose a firing rule. It states what *every* executor has to honour.

What the contract requires so far (see also "how both is protected" below):

* **Input is an event.** Receiving an input instantly activates that input node
  and changes nothing else. Spreading happens only as time passes.
* **External time is physics.** Running for no time changes nothing, and running
  for `t` then `u` is the same as running for `t + u`.
* **Activation only travels real paths.** After running, any active node was
  either active already or reachable from something active along real
  excitatory connections. Nothing lights up from nowhere.

How "both" is protected, in two ways:

* each node's state keeps its excitatory drive and its inhibitory drive as **two
  separate quantities**, and `Magnitude` has no subtraction, so an executor written
  for every kind of magnitude cannot compute "excitation minus inhibition";
* **conflict always takes time**: inhibition may silence a node, as in a brain,
  but never instantly. Once a node is in a `Both` state, it stays in that state for
  some real stretch of time before anything can resolve it. So no executor can
  settle excitation against inhibition with a quick comparison (treating excitation
  as "true" and letting the larger win): the conflict is always there for a while,
  the way a losing image in binocular rivalry fades rather than vanishing at once.

Anyone building an executor has to work within this.

Signals are allowed to **fizzle**. Sending activation costs something (in a brain,
biochemistry; in silicon, energy budgets, noise, thresholds), so the contract never
promises that a push arrives. What it does require is that **stronger connections
fizzle less**: if a push got through, it would still have got through had the
excitatory connections been stronger. Because excitation and inhibition are never
netted, extra excitation can't be cancelled by the extra inhibition it might trigger
elsewhere. (This is the deterministic version; a probabilistic one, where stronger
connections fizzle *less often*, needs probability theory and comes later.)

Strengths change with use according to a `LearningRule` the executor supplies:
change depends smoothly on how strongly the target responded, weakening below a
crossover point and strengthening above it, and the crossover point slides with
the target's recent activity. Requiring that each run actually applies the rule
comes once response and timing are defined.

The contract stays neutral about goals. Objectives (creativity, accuracy,
efficiency) belong to an outside judge, never to the contract.

The contract is deliberately weak so far: `inert_lawful` shows a machine where
nothing ever spreads satisfies it. Requirements that activation actually spreads,
and that strengths change with use, come next.
-/

/-- The state of a machine: its network, which nodes are active, and each
node's excitatory and inhibitory drive, kept separate. -/
structure MachineState (R T M : Type) [Magnitude T] [Magnitude M] where
  network : Network R T M
  active : Activity R
  excitation : R → M
  inhibition : R → M

/-- `a` reaches `b`: a chain of real excitatory links (possibly empty). -/
inductive Network.Reaches {R T M : Type} [Magnitude T] [Magnitude M]
    (n : Network R T M) : R → R → Prop where
  | refl (a : R) : n.Reaches a a
  | step {a b c : R} : n.Linked a b → n.Reaches b c → n.Reaches a c

/-- Reaching is transitive. -/
theorem Network.Reaches.trans {R T M : Type} [Magnitude T] [Magnitude M]
    {n : Network R T M} {a b c : R} (h₁ : n.Reaches a b) (h₂ : n.Reaches b c) :
    n.Reaches a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step hl _ ih => exact .step hl (ih h₂)

/-- Two lists related item by item. -/
inductive Pointwise {α β : Type} (P : α → β → Prop) : List α → List β → Prop where
  | nil : Pointwise P [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      P a b → Pointwise P as bs → Pointwise P (a :: as) (b :: bs)

/-- `c'` is `c` with excitatory strength at least as high, and nothing else changed. -/
def Connection.ExciteLE {R T M : Type} [Magnitude T] [Magnitude M]
    (c c' : Connection R T M) : Prop :=
  c.source = c'.source ∧ c.target = c'.target ∧ c.inhibit = c'.inhibit ∧
    c.excitePlasticity = c'.excitePlasticity ∧ c.inhibitPlasticity = c'.inhibitPlasticity ∧
    c.excite ≤ c'.excite

/-- `s'` is `s` with every excitatory connection at least as strong, and nothing
else changed. -/
def MachineState.ExciteLE {R T M : Type} [Magnitude T] [Magnitude M]
    (s s' : MachineState R T M) : Prop :=
  s'.active = s.active ∧ s'.excitation = s.excitation ∧ s'.inhibition = s.inhibition ∧
    Pointwise Connection.ExciteLE s.network.connections s'.network.connections

/-- An executor: which nodes are inputs, what happens when an input arrives,
and how the machine runs over external time. -/
structure Executor (R T M : Type) [Magnitude T] [Magnitude M] where
  inputs : R → Prop
  receive : MachineState R T M → R → MachineState R T M
  run : T → MachineState R T M → MachineState R T M
  /-- How strengths change with use. Every executor must supply a rule of this
  shape; each may pick its own curve. -/
  learning : LearningRule M

/-- The contract every executor must satisfy. -/
structure Executor.Lawful {R T M : Type} [Magnitude T] [Magnitude M]
    (E : Executor R T M) : Prop where
  /-- Receiving an input activates that input node. -/
  receive_active : ∀ s r, E.inputs r → (E.receive s r).active r
  /-- Receiving an input changes no other node's activity. -/
  receive_others : ∀ s r x, E.inputs r → x ≠ r →
    ((E.receive s r).active x ↔ s.active x)
  /-- Receiving an input doesn't change the network. -/
  receive_network : ∀ s r, E.inputs r → (E.receive s r).network = s.network
  /-- Only input nodes receive input. -/
  receive_noninput : ∀ s r, ¬ E.inputs r → E.receive s r = s
  /-- Running for no time changes nothing. -/
  run_zero : ∀ s, E.run (Magnitude.zero : T) s = s
  /-- Running for `t` then `u` is running for `t + u`. -/
  run_add : ∀ s (t u : T), E.run (t + u) s = E.run u (E.run t s)
  /-- Conflict always takes time: a node in a both state stays in it for some
  positive stretch of time. Inhibition can win eventually, never instantly. -/
  conflict_takes_time : ∀ s r, s.network.Both s.active r →
    ∃ δ : T, (Magnitude.zero : T) < δ ∧
      ∀ t : T, t < δ → (E.run t s).network.Both (E.run t s).active r
  /-- Stronger connections fizzle less: if a push reached `r`, it would still have
  reached `r` with stronger excitatory connections. Delivery itself is never
  promised. -/
  stronger_fizzles_less : ∀ (s s' : MachineState R T M) (t : T) r, s.ExciteLE s' →
    (Magnitude.zero : M) < (E.run t s).excitation r →
    (Magnitude.zero : M) < (E.run t s').excitation r
  /-- Activation only travels real paths. -/
  real_paths : ∀ s (t : T) r, (E.run t s).active r →
    ∃ a, s.active a ∧ s.network.Reaches a r

/-- A machine where nothing ever happens except inputs switching on. -/
def Executor.inert (R T M : Type) [Magnitude T] [Magnitude M] : Executor R T M where
  inputs := fun _ => True
  receive := fun s r => { s with active := fun x => x = r ∨ s.active x }
  run := fun _ s => s
  learning := LearningRule.still M

/-- The inert machine satisfies the contract, so the contract is consistent, and
also too weak on its own: it doesn't yet require anything to spread. -/
theorem Executor.inert_lawful (R T M : Type) [Magnitude T] [Magnitude M] :
    (Executor.inert R T M).Lawful where
  receive_active := fun _ _ _ => Or.inl rfl
  receive_others := fun _ _ _ _ hx => ⟨fun h => h.resolve_left hx, Or.inr⟩
  receive_network := fun _ _ _ => rfl
  receive_noninput := fun _ _ h => absurd trivial h
  run_zero := fun _ => rfl
  run_add := fun _ _ _ => rfl
  stronger_fizzles_less := fun s s' _ r h hpos => by
    show (Magnitude.zero : M) < s'.excitation r
    rw [h.2.1]; exact hpos
  conflict_takes_time := fun _ _ h =>
    let ⟨δ, hδ⟩ := (Magnitude.exists_pos : ∃ a : T, Magnitude.zero < a)
    ⟨δ, hδ, fun _ _ => h⟩
  real_paths := fun _ _ r h => ⟨r, h, .refl r⟩

/-- Running twice in a row still only activates things reachable from what was
active at the very start. -/
theorem Executor.Lawful.real_paths_twice {R T M : Type} [Magnitude T] [Magnitude M]
    {E : Executor R T M} (hE : E.Lawful) (s : MachineState R T M) (t u : T) (r : R)
    (h : (E.run u (E.run t s)).active r) :
    ∃ a, s.active a ∧ s.network.Reaches a r := by
  rw [← hE.run_add] at h
  exact hE.real_paths s (t + u) r h
