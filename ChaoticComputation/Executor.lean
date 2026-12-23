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
* **inhibition never wins outright**: a node that is active and still has
  excitatory drive stays active, however strong the inhibition. Letting the larger
  of the two simply win would erase "both" by comparison instead of subtraction, so
  it is forbidden. Inhibition marks a conflict (a `Both` state, and later, learning
  from conflict); it never silences on its own. A node goes quiet only when its
  excitation fades.

This is stricter than brains, where inhibition can silence a cell. It is a
deliberate choice: anyone building an executor has to work within it.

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

/-- An executor: which nodes are inputs, what happens when an input arrives,
and how the machine runs over external time. -/
structure Executor (R T M : Type) [Magnitude T] [Magnitude M] where
  inputs : R → Prop
  receive : MachineState R T M → R → MachineState R T M
  run : T → MachineState R T M → MachineState R T M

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
  /-- Inhibition never wins outright: an active node that still has excitatory
  drive stays active, however strong its inhibition. -/
  inhibition_never_silences : ∀ s (t : T) r, s.active r →
    (Magnitude.zero : M) < (E.run t s).excitation r → (E.run t s).active r
  /-- Activation only travels real paths. -/
  real_paths : ∀ s (t : T) r, (E.run t s).active r →
    ∃ a, s.active a ∧ s.network.Reaches a r

/-- A machine where nothing ever happens except inputs switching on. -/
def Executor.inert (R T M : Type) [Magnitude T] [Magnitude M] : Executor R T M where
  inputs := fun _ => True
  receive := fun s r => { s with active := fun x => x = r ∨ s.active x }
  run := fun _ s => s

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
  inhibition_never_silences := fun _ _ _ h _ => h
  real_paths := fun _ _ r h => ⟨r, h, .refl r⟩

/-- Running twice in a row still only activates things reachable from what was
active at the very start. -/
theorem Executor.Lawful.real_paths_twice {R T M : Type} [Magnitude T] [Magnitude M]
    {E : Executor R T M} (hE : E.Lawful) (s : MachineState R T M) (t u : T) (r : R)
    (h : (E.run u (E.run t s)).active r) :
    ∃ a, s.active a ∧ s.network.Reaches a r := by
  rw [← hE.run_add] at h
  exact hE.real_paths s (t + u) r h
