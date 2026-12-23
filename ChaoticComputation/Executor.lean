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
elsewhere. (Together with fairness below, this replaces any need for probabilities.)

**A node's response over time** has three parts, like a neuron's voltage, spikes
and lingering calcium: its drives (excitation and inhibition, separate), whether it
is active, and a slow **trace** of recent activity. Activity builds trace; quiet
lets it fade. **Modulation** (like serotonin) arrives only through real
modulatory connections and tunes how a node learns.

**Learning is applied.** Each executor supplies a `LearningRule`, and every run
must move each connection in the direction that rule says: strengthen when the
target's trace ends above the crossover point, weaken when below. The crossover
point comes from the target's earlier trace and the modulation reaching it.
**Conflict builds inhibition**: while both ends of an inhibitory connection are
active, its inhibition does not shrink.

**Fairness.** A single push may fizzle, but a connection that keeps being
driven can't fizzle forever: if its source stays active, its push reaches the
target at some point. This needs no probabilities. Fizzling can come from real
randomness (even quantum randomness), from chaos, or from plain messiness; the
contract doesn't care which. It is what rules out a machine where nothing ever
gets through. Excitation, like modulation, only arrives through real
connections.

**Growth.** The network can grow, in two ways, and only while there are free
resources. *Recruitment*: two nodes active together can sprout a new connection
between them. *Birth from conflict*: a brand-new node can appear, attached to a
node in a both state (things that keep getting tangled, like overlapping
experiences that new neurons help hold apart). Newborn connections start at zero
maturity: they aren't part of the mind yet, and can be deleted if never used.
Anything that has been used at all can only fade, never be deleted, and nothing in
use right now is ever deleted.

Growth is **mandatory but unhurried**: if a node stays in a both state and there
are resources and room, something new grows at some point. Nothing says how soon,
so growth can become rare and slow, as with age, but never stops for good while
conflict lasts. So a machine with frozen structure can't meet the contract.

Still open: **timing** (a push just before the target fires counting more)
needs a record of when nodes fired, which the state doesn't keep yet; and the
program's growth schedule.

The contract stays neutral about goals. Objectives (creativity, accuracy,
efficiency) belong to an outside judge, never to the contract.

`minimal_lawful` shows a simple machine that meets the whole contract, growth
included, so the requirements don't contradict each other.
-/

/-- The state of a machine: its network, and each node's response, which has
three parts (like a neuron's voltage, spikes and lingering calcium):

* its **drives**: excitation and inhibition arriving now, kept separate;
* whether it is **active** (firing);
* its **trace**: a slow memory of its recent activity, which drives learning;

plus the **modulation** reaching it, which tunes how it responds and learns. -/
structure MachineState (R T M : Type) [Magnitude T] [Magnitude M] where
  network : Network R T M
  active : Activity R
  excitation : R → M
  inhibition : R → M
  trace : R → M
  modulation : R → M
  /-- Free capacity for growth. With none left, nothing new can grow. -/
  resources : M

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
    c.modulate = c'.modulate ∧ c.maturity = c'.maturity ∧
    c.excitePlasticity = c'.excitePlasticity ∧ c.inhibitPlasticity = c'.inhibitPlasticity ∧
    c.modulatePlasticity = c'.modulatePlasticity ∧
    c.excite ≤ c'.excite

/-- `s'` is `s` with every excitatory connection at least as strong, and nothing
else changed. -/
def MachineState.ExciteLE {R T M : Type} [Magnitude T] [Magnitude M]
    (s s' : MachineState R T M) : Prop :=
  s'.active = s.active ∧ s'.excitation = s.excitation ∧ s'.inhibition = s.inhibition ∧
    s'.trace = s.trace ∧ s'.modulation = s.modulation ∧ s'.resources = s.resources ∧
    Pointwise Connection.ExciteLE s.network.connections s'.network.connections

/-- A list related to itself item by item, when the relation holds for every item. -/
theorem Pointwise.refl {α : Type} {P : α → α → Prop} (h : ∀ a, P a a) :
    ∀ l : List α, Pointwise P l l
  | [] => .nil
  | a :: as => .cons (h a) (Pointwise.refl h as)

/-- `c'` is `c` with possibly different strengths, but the same two ends. -/
def Connection.SameEnds {R T M : Type} [Magnitude T] [Magnitude M]
    (c c' : Connection R T M) : Prop :=
  c.source = c'.source ∧ c.target = c'.target

/-- Connection `c` still exists in state `s'` (possibly with new strengths). -/
def MachineState.Survives {R T M : Type} [Magnitude T] [Magnitude M]
    (s' : MachineState R T M) (c : Connection R T M) : Prop :=
  ∃ c' ∈ s'.network.connections, c.SameEnds c'

/-- Node `r` is part of the network: some connection touches it. -/
def Network.Has {R T M : Type} [Magnitude T] [Magnitude M]
    (n : Network R T M) (r : R) : Prop :=
  ∃ c ∈ n.connections, c.source = r ∨ c.target = r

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
  /-- Anything that has been used at all can only fade, never be deleted. -/
  used_never_deleted : ∀ s (t : T), ∀ c ∈ s.network.connections,
    (Magnitude.zero : M) < c.maturity → (E.run t s).Survives c
  /-- A connection in use right now (both ends active) is never deleted. -/
  in_use_kept : ∀ s (t : T), ∀ c ∈ s.network.connections,
    s.active c.source → s.active c.target → (E.run t s).Survives c
  /-- Growth is justified: every connection after a run either existed before, or
  grew while there were resources, in one of two ways. **Recruitment**: it joins two
  nodes that were active together. **Birth from conflict**: it attaches a brand-new
  node to a node that was in a both state. -/
  growth_justified : ∀ s (t : T), ∀ c' ∈ (E.run t s).network.connections,
    (∃ c ∈ s.network.connections, c.SameEnds c') ∨
    ((Magnitude.zero : M) < s.resources ∧
      ((s.active c'.source ∧ s.active c'.target) ∨
       (¬ s.network.Has c'.source ∧ s.network.Both s.active c'.target) ∨
       (¬ s.network.Has c'.target ∧ s.network.Both s.active c'.source)))
  /-- Growth is mandatory, but unhurried: if a node stays in a both state and there
  are free resources (and room for a new node), something new grows at some point.
  Nothing says how soon, so growth can become rare and slow (as with age), but it
  never stops for good while conflict lasts. -/
  eventually_grows : ∀ s (r : R),
    (∀ t : T, (E.run t s).network.Both (E.run t s).active r) →
    (Magnitude.zero : M) < s.resources → (∃ x : R, ¬ s.network.Has x) →
    ∃ t : T, ∃ c' ∈ (E.run t s).network.connections,
      ¬ ∃ c ∈ s.network.connections, c.SameEnds c'
  /-- Newborns aren't established: a connection that didn't exist before starts at
  zero maturity, so it survives only if it gets used. -/
  newborn_unestablished : ∀ s (t : T), ∀ c' ∈ (E.run t s).network.connections,
    ¬ (∃ c ∈ s.network.connections, c.SameEnds c') → c'.maturity = Magnitude.zero
  /-- A node that stays active never loses trace: activity builds memory. -/
  trace_builds : ∀ s (t : T) r, s.active r → (E.run t s).active r →
    s.trace r ≤ (E.run t s).trace r
  /-- A node that stays quiet never gains trace: memory fades without activity. -/
  trace_fades : ∀ s (t : T) r, ¬ s.active r → ¬ (E.run t s).active r →
    (E.run t s).trace r ≤ s.trace r
  /-- Modulation only arrives through real modulatory connections. -/
  modulation_real : ∀ s (t : T) r,
    (Magnitude.zero : M) < (E.run t s).modulation r →
    (Magnitude.zero : M) < s.modulation r ∨
      ∃ c ∈ s.network.connections, c.target = r ∧ (Magnitude.zero : M) < c.modulate
  /-- Learning is applied: each connection moves in the direction its learning
  rule says, judged by how its target's trace compares with the crossover point
  (set by the target's earlier trace and the modulation reaching it). -/
  learning_applied : ∀ s (t : T), ∀ c ∈ s.network.connections, (E.run t s).Survives c →
    ∃ c' ∈ (E.run t s).network.connections, c.SameEnds c' ∧
      let θ := E.learning.threshold (s.trace c.target) (s.modulation c.target)
      let y := (E.run t s).trace c.target
      (θ < y → c.excite ≤ c'.excite) ∧ (y < θ → c'.excite ≤ c.excite)
  /-- Conflict builds inhibition: while both ends of an inhibitory connection are
  active (a both state), its inhibitory strength does not shrink. -/
  conflict_builds_inhibition : ∀ s (t : T), ∀ c ∈ s.network.connections,
    (E.run t s).Survives c →
    ∃ c' ∈ (E.run t s).network.connections, c.SameEnds c' ∧
      (s.active c.source → s.active c.target →
        (Magnitude.zero : M) < c.inhibit → c.inhibit ≤ c'.inhibit)
  /-- Excitation only arrives through real excitatory connections. -/
  excitation_real : ∀ s (t : T) r,
    (Magnitude.zero : M) < (E.run t s).excitation r →
    (Magnitude.zero : M) < s.excitation r ∨
      ∃ c ∈ s.network.connections, c.target = r ∧ (Magnitude.zero : M) < c.excite
  /-- Fairness: a connection that keeps being driven can't fizzle forever. If its
  source stays active, its push reaches the target at some point. Nothing says
  when, and nothing says whether the delays are random, chaotic or just messy. -/
  eventually_delivers : ∀ s, ∀ c ∈ s.network.connections,
    (Magnitude.zero : M) < c.excite → (∀ t : T, (E.run t s).active c.source) →
    ∃ t : T, (Magnitude.zero : M) < (E.run t s).excitation c.target
  /-- Activation only travels real paths. -/
  real_paths : ∀ s (t : T) r, (E.run t s).active r →
    ∃ a, s.active a ∧ s.network.Reaches a r

/-! ## A machine that meets the contract

To show the contract can be met at all, here is about the simplest machine that
does: whenever any time passes, every node fed by an excitatory connection
receives some excitation, and nothing else changes. It is not a brain-like
engine, just proof that the requirements don't contradict each other. It is
handed a positive value and a way to check which nodes are fed, so it needs no
classical logic. -/

theorem Magnitude.lt_of_lt_of_le {M : Type} [Magnitude M] {a b c : M}
    (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Magnitude.lt_iff] at h1 ⊢
  refine ⟨Magnitude.le_trans _ _ _ h1.1 h2, fun hac => h1.2 ?_⟩
  subst hac
  exact Magnitude.le_antisymm _ _ h1.1 h2

theorem Magnitude.add_zero {M : Type} [Magnitude M] (a : M) :
    a + (Magnitude.zero : M) = a := by
  rw [Magnitude.add_comm]; exact Magnitude.zero_add a

theorem Magnitude.eq_zero_of_add_eq_zero {M : Type} [Magnitude M] {t u : M}
    (h : t + u = Magnitude.zero) : t = Magnitude.zero := by
  have h1 : t + (Magnitude.zero : M) ≤ t + u :=
    Magnitude.add_le_add_left _ _ t (Magnitude.zero_le u)
  rw [Magnitude.add_zero, h] at h1
  exact Magnitude.le_antisymm _ _ h1 (Magnitude.zero_le t)

theorem Magnitude.ne_zero_of_pos {M : Type} [Magnitude M] {t : M}
    (h : (Magnitude.zero : M) < t) : t ≠ Magnitude.zero :=
  fun e => ((Magnitude.lt_iff _ _).mp h).2 e.symm

theorem Pointwise.exists_of_mem {α β : Type} {P : α → β → Prop}
    {l : List α} {l' : List β} (h : Pointwise P l l') {a : α} (ha : a ∈ l) :
    ∃ b ∈ l', P a b := by
  revert ha
  induction h with
  | nil => intro ha; cases ha
  | cons hab _ ih =>
    intro ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨b, hb, hP⟩ := ih hmem
      exact ⟨b, by simp [hb], hP⟩

/-- Node `r` is fed by some excitatory connection. -/
def MachineState.Fed {R T M : Type} [Magnitude T] [Magnitude M]
    (s : MachineState R T M) (r : R) : Prop :=
  ∃ c ∈ s.network.connections, c.target = r ∧ (Magnitude.zero : M) < c.excite

/-- Every fed node receives excitation `a`; nothing else changes. -/
def MachineState.push {R T M : Type} [Magnitude T] [Magnitude M]
    (s : MachineState R T M) (a : M) [DecidablePred s.Fed] : MachineState R T M :=
  { s with excitation := fun r => if s.Fed r then a else s.excitation r }

theorem MachineState.push_excitation {R T M : Type} [Magnitude T] [Magnitude M]
    (s : MachineState R T M) (a : M) [DecidablePred s.Fed] (r : R) :
    (s.Fed r ∧ (s.push a).excitation r = a) ∨
      (¬ s.Fed r ∧ (s.push a).excitation r = s.excitation r) := by
  unfold MachineState.push
  by_cases h : s.Fed r
  · left; exact ⟨h, by simp [h]⟩
  · right; exact ⟨h, by simp [h]⟩

theorem MachineState.ext' {R T M : Type} [Magnitude T] [Magnitude M]
    {s₁ s₂ : MachineState R T M} (hn : s₁.network = s₂.network)
    (ha : s₁.active = s₂.active) (he : s₁.excitation = s₂.excitation)
    (hi : s₁.inhibition = s₂.inhibition) (ht : s₁.trace = s₂.trace)
    (hm : s₁.modulation = s₂.modulation) (hr : s₁.resources = s₂.resources) :
    s₁ = s₂ := by
  cases s₁; cases s₂; simp only at hn ha he hi ht hm hr; subst hn ha he hi ht hm hr; rfl

theorem MachineState.push_push {R T M : Type} [Magnitude T] [Magnitude M]
    [hF : ∀ s : MachineState R T M, DecidablePred s.Fed]
    (s : MachineState R T M) (a : M) : (s.push a).push a = s.push a := by
  have hexc : ((s.push a).push a).excitation = (s.push a).excitation := by
    funext r
    rcases MachineState.push_excitation (s.push a) a r with ⟨hf, e⟩ | ⟨_, e⟩
    · rw [e]
      rcases MachineState.push_excitation s a r with ⟨_, e2⟩ | ⟨hnf, _⟩
      · exact e2.symm
      · exact absurd hf hnf
    · exact e
  exact MachineState.ext' (s₁ := (s.push a).push a) (s₂ := s.push a) rfl rfl hexc rfl rfl rfl rfl

/-- A newborn connection grown off `c`'s target to a new node `x`: zero maturity
and no strength yet. -/
def Connection.child {R T M : Type} [Magnitude T] [Magnitude M]
    (c : Connection R T M) (x : R) : Connection R T M :=
  { source := c.target, target := x,
    excite := Magnitude.zero, inhibit := Magnitude.zero, modulate := Magnitude.zero,
    maturity := Magnitude.zero,
    excitePlasticity := c.excitePlasticity, inhibitPlasticity := c.inhibitPlasticity,
    modulatePlasticity := c.modulatePlasticity }

/-- Grow a new node `x` off `c`'s target, using up the free resources. -/
def MachineState.growWith {R T M : Type} [Magnitude T] [Magnitude M]
    (s : MachineState R T M) (c : Connection R T M) (x : R) : MachineState R T M :=
  { s with network := ⟨s.network.connections ++ [c.child x]⟩, resources := Magnitude.zero }

/-- If some inhibitory connection has both ends active (a conflict) and there are
resources, grow a new node off the conflicted node. -/
def MachineState.grow {R T M : Type} [Magnitude T] [Magnitude M]
    [∀ (s : MachineState R T M) (r : R), Decidable (s.active r)]
    [∀ a b : M, Decidable (a < b)]
    (s : MachineState R T M) (fresh : Network R T M → R) : MachineState R T M :=
  match s.network.connections.find?
      (fun c => decide (s.active c.source ∧ s.active c.target ∧ Magnitude.zero < c.inhibit)) with
  | none => s
  | some c => if Magnitude.zero < s.resources then s.growWith c (fresh s.network) else s

section growing
variable {R T M : Type} [Magnitude T] [Magnitude M]
  [∀ (s : MachineState R T M) (r : R), Decidable (s.active r)]
  [∀ a b : M, Decidable (a < b)]

theorem MachineState.grow_cases (s : MachineState R T M) (f : Network R T M → R) :
    s.grow f = s ∨ ∃ c ∈ s.network.connections, s.active c.source ∧ s.active c.target ∧
      (Magnitude.zero : M) < c.inhibit ∧ (Magnitude.zero : M) < s.resources ∧
      s.grow f = s.growWith c (f s.network) := by
  unfold MachineState.grow
  split
  · exact Or.inl rfl
  · rename_i c hc
    split
    · rename_i hr
      have hmem := List.mem_of_find?_eq_some hc
      have hp := List.find?_some hc
      simp only [decide_eq_true_eq] at hp
      exact Or.inr ⟨c, hmem, hp.1, hp.2.1, hp.2.2, hr, rfl⟩
    · exact Or.inl rfl

theorem MachineState.grow_active (s : MachineState R T M) (f : Network R T M → R) :
    (s.grow f).active = s.active := by
  rcases s.grow_cases f with h | ⟨_, _, _, _, _, _, h⟩ <;> rw [h] <;> rfl

theorem MachineState.grow_excitation (s : MachineState R T M) (f : Network R T M → R) :
    (s.grow f).excitation = s.excitation := by
  rcases s.grow_cases f with h | ⟨_, _, _, _, _, _, h⟩ <;> rw [h] <;> rfl

theorem MachineState.grow_trace (s : MachineState R T M) (f : Network R T M → R) :
    (s.grow f).trace = s.trace := by
  rcases s.grow_cases f with h | ⟨_, _, _, _, _, _, h⟩ <;> rw [h] <;> rfl

theorem MachineState.grow_modulation (s : MachineState R T M) (f : Network R T M → R) :
    (s.grow f).modulation = s.modulation := by
  rcases s.grow_cases f with h | ⟨_, _, _, _, _, _, h⟩ <;> rw [h] <;> rfl

theorem MachineState.grow_mem (s : MachineState R T M) (f : Network R T M → R)
    {c : Connection R T M} (hc : c ∈ s.network.connections) :
    c ∈ (s.grow f).network.connections := by
  rcases s.grow_cases f with h | ⟨_, _, _, _, _, _, h⟩ <;> rw [h]
  · exact hc
  · simp [MachineState.growWith, hc]

theorem MachineState.grow_new (s : MachineState R T M) (f : Network R T M → R)
    {c' : Connection R T M} (hc' : c' ∈ (s.grow f).network.connections) :
    c' ∈ s.network.connections ∨ ∃ c ∈ s.network.connections, s.active c.source ∧
      s.active c.target ∧ (Magnitude.zero : M) < c.inhibit ∧
      (Magnitude.zero : M) < s.resources ∧ c' = c.child (f s.network) := by
  rcases s.grow_cases f with h | ⟨c, hc, h1, h2, h3, hr, h⟩
  · rw [h] at hc'; exact Or.inl hc'
  · rw [h] at hc'
    simp only [MachineState.growWith, List.mem_append, List.mem_singleton] at hc'
    rcases hc' with hold | hnew
    · exact Or.inl hold
    · exact Or.inr ⟨c, hc, h1, h2, h3, hr, hnew⟩

theorem MachineState.grow_grow (s : MachineState R T M) (f : Network R T M → R) :
    (s.grow f).grow f = s.grow f := by
  rcases s.grow_cases f with h | ⟨c, _, _, _, _, _, h⟩
  · rw [h]; exact h
  · rw [h]
    unfold MachineState.grow
    split
    · rfl
    · split
      · rename_i hlt
        exact absurd rfl ((Magnitude.lt_iff _ _).mp hlt).2
      · rfl

theorem MachineState.grow_grows (s : MachineState R T M) (f : Network R T M → R)
    (hc : ∃ c ∈ s.network.connections, s.active c.source ∧ s.active c.target ∧
      (Magnitude.zero : M) < c.inhibit)
    (hr : (Magnitude.zero : M) < s.resources) :
    ∃ c ∈ s.network.connections, s.grow f = s.growWith c (f s.network) := by
  unfold MachineState.grow
  split
  · rename_i hnone
    obtain ⟨c, hcm, h1, h2, h3⟩ := hc
    have := (List.find?_eq_none.mp hnone) c hcm
    simp only [decide_eq_true_eq] at this
    exact absurd ⟨h1, h2, h3⟩ this
  · rename_i c hsome
    split
    · exact ⟨c, List.mem_of_find?_eq_some hsome, rfl⟩
    · rename_i hnr; exact absurd hr hnr

theorem MachineState.grow_fed (s : MachineState R T M) (f : Network R T M → R) (r : R) :
    (s.grow f).Fed r ↔ s.Fed r := by
  constructor
  · rintro ⟨c, hc, ht, he⟩
    rcases s.grow_new f hc with hold | ⟨_, _, _, _, _, _, hnew⟩
    · exact ⟨c, hold, ht, he⟩
    · subst hnew
      exact absurd rfl ((Magnitude.lt_iff _ _).mp he).2
  · rintro ⟨c, hc, ht, he⟩
    exact ⟨c, s.grow_mem f hc, ht, he⟩

theorem MachineState.push_grow_push (s : MachineState R T M) (a : M)
    [∀ s : MachineState R T M, DecidablePred s.Fed] (f : Network R T M → R) :
    ((s.push a).grow f).push a = (s.push a).grow f := by
  have hexc : (((s.push a).grow f).push a).excitation = ((s.push a).grow f).excitation := by
    funext r
    rcases MachineState.push_excitation ((s.push a).grow f) a r with ⟨hf, e⟩ | ⟨_, e⟩
    · rw [e, MachineState.grow_excitation]
      have hf' : (s.push a).Fed r := ((s.push a).grow_fed f r).mp hf
      rcases MachineState.push_excitation s a r with ⟨_, e2⟩ | ⟨hnf, _⟩
      · exact e2.symm
      · exact absurd hf' hnf
    · exact e
  exact MachineState.ext' (s₁ := ((s.push a).grow f).push a) (s₂ := (s.push a).grow f)
    rfl rfl hexc rfl rfl rfl rfl

end growing

/-- An example machine, given a value `a` to deliver and a way `fresh` to name a
new node. Whenever time passes, fed nodes receive excitation, and if some node is
in conflict and there are resources, one new node grows off it (using them up). -/
def Executor.minimal (R T M : Type) [Magnitude T] [Magnitude M] [DecidableEq T]
    [∀ s : MachineState R T M, DecidablePred s.Fed]
    [∀ (s : MachineState R T M) (r : R), Decidable (s.active r)]
    [∀ a b : M, Decidable (a < b)]
    (a : M) (fresh : Network R T M → R) : Executor R T M where
  inputs := fun _ => True
  receive := fun s r => { s with active := fun x => x = r ∨ s.active x }
  run := fun t s => if t = Magnitude.zero then s else (s.push a).grow fresh
  learning := LearningRule.still M

section minimalFacts
variable {R T M : Type} [Magnitude T] [Magnitude M] [DecidableEq T]
  [∀ s : MachineState R T M, DecidablePred s.Fed]
  [∀ (s : MachineState R T M) (r : R), Decidable (s.active r)]
  [∀ a b : M, Decidable (a < b)]
  {a : M} {fresh : Network R T M → R}

theorem Executor.minimal_run_zero (s : MachineState R T M) :
    (Executor.minimal R T M a fresh).run Magnitude.zero s = s := by
  unfold Executor.minimal; simp

theorem Executor.minimal_run_pos {t : T} (ht : t ≠ Magnitude.zero) (s : MachineState R T M) :
    (Executor.minimal R T M a fresh).run t s = (s.push a).grow fresh := by
  unfold Executor.minimal; simp [ht]

theorem Executor.minimal_active (t : T) (s : MachineState R T M) :
    ((Executor.minimal R T M a fresh).run t s).active = s.active := by
  by_cases ht : t = Magnitude.zero
  · subst ht; rw [Executor.minimal_run_zero]
  · rw [Executor.minimal_run_pos ht, MachineState.grow_active]; rfl

theorem Executor.minimal_trace (t : T) (s : MachineState R T M) :
    ((Executor.minimal R T M a fresh).run t s).trace = s.trace := by
  by_cases ht : t = Magnitude.zero
  · subst ht; rw [Executor.minimal_run_zero]
  · rw [Executor.minimal_run_pos ht, MachineState.grow_trace]; rfl

theorem Executor.minimal_modulation (t : T) (s : MachineState R T M) :
    ((Executor.minimal R T M a fresh).run t s).modulation = s.modulation := by
  by_cases ht : t = Magnitude.zero
  · subst ht; rw [Executor.minimal_run_zero]
  · rw [Executor.minimal_run_pos ht, MachineState.grow_modulation]; rfl

theorem Executor.minimal_mem (t : T) (s : MachineState R T M) {c : Connection R T M}
    (hc : c ∈ s.network.connections) :
    c ∈ ((Executor.minimal R T M a fresh).run t s).network.connections := by
  by_cases ht : t = Magnitude.zero
  · subst ht; rw [Executor.minimal_run_zero]; exact hc
  · rw [Executor.minimal_run_pos ht]; exact (s.push a).grow_mem fresh hc

end minimalFacts

/-- The example machine meets the whole contract, growth included, as long as it
delivers a positive value and `fresh` always names a node not yet in the network. -/
theorem Executor.minimal_lawful (R T M : Type) [Magnitude T] [Magnitude M] [DecidableEq T]
    [∀ s : MachineState R T M, DecidablePred s.Fed]
    [∀ (s : MachineState R T M) (r : R), Decidable (s.active r)]
    [∀ a b : M, Decidable (a < b)]
    (a : M) (ha : (Magnitude.zero : M) < a)
    (fresh : Network R T M → R) (hfresh : ∀ n : Network R T M, ¬ n.Has (fresh n)) :
    (Executor.minimal R T M a fresh).Lawful where
  receive_active := fun _ _ _ => Or.inl rfl
  receive_others := fun _ _ _ _ hx => ⟨fun h => h.resolve_left hx, Or.inr⟩
  receive_network := fun _ _ _ => rfl
  receive_noninput := fun _ _ h => absurd trivial h
  run_zero := fun s => Executor.minimal_run_zero s
  run_add := by
    intro s t u
    by_cases ht : t = Magnitude.zero
    · subst ht
      rw [Magnitude.zero_add, Executor.minimal_run_zero]
    · by_cases hu : u = Magnitude.zero
      · subst hu
        rw [Magnitude.add_zero, Executor.minimal_run_zero]
      · have htu : t + u ≠ Magnitude.zero :=
          fun h => ht (Magnitude.eq_zero_of_add_eq_zero h)
        rw [Executor.minimal_run_pos htu, Executor.minimal_run_pos ht,
          Executor.minimal_run_pos hu, MachineState.push_grow_push, MachineState.grow_grow]
  stronger_fizzles_less := by
    intro s s' t r h hpos
    obtain ⟨_, hexc, _, _, _, _, hpw⟩ := h
    by_cases ht : t = Magnitude.zero
    · subst ht
      rw [Executor.minimal_run_zero] at hpos ⊢
      rw [hexc]; exact hpos
    · rw [Executor.minimal_run_pos ht, MachineState.grow_excitation] at hpos ⊢
      rcases MachineState.push_excitation s' a r with ⟨_, e⟩ | ⟨hnf, e⟩
      · rw [e]; exact ha
      · rw [e, hexc]
        rcases MachineState.push_excitation s a r with ⟨hf, _⟩ | ⟨_, e2⟩
        · exfalso; apply hnf
          obtain ⟨c, hc, hct, hce⟩ := hf
          obtain ⟨c', hc', _, hT, _, _, _, _, _, _, hle⟩ := hpw.exists_of_mem hc
          exact ⟨c', hc', hT ▸ hct, Magnitude.lt_of_lt_of_le hce hle⟩
        · rw [e2] at hpos; exact hpos
  conflict_takes_time := by
    intro s r h
    obtain ⟨δ, hδ⟩ := (Magnitude.exists_pos : ∃ x : T, Magnitude.zero < x)
    refine ⟨δ, hδ, fun t _ => ?_⟩
    obtain ⟨hr, c, hc, ht, hs, hi⟩ := h
    rw [Executor.minimal_active]
    exact ⟨hr, c, Executor.minimal_mem t s hc, ht, hs, hi⟩
  used_never_deleted := by
    intro s t c hc _
    exact ⟨c, Executor.minimal_mem t s hc, rfl, rfl⟩
  in_use_kept := by
    intro s t c hc _ _
    exact ⟨c, Executor.minimal_mem t s hc, rfl, rfl⟩
  growth_justified := by
    intro s t c' hc'
    by_cases ht : t = Magnitude.zero
    · subst ht
      rw [Executor.minimal_run_zero] at hc'
      exact Or.inl ⟨c', hc', rfl, rfl⟩
    · rw [Executor.minimal_run_pos ht] at hc'
      rcases (s.push a).grow_new fresh hc' with hold | ⟨c, hc, h1, h2, h3, hr, hnew⟩
      · exact Or.inl ⟨c', hold, rfl, rfl⟩
      · subst hnew
        refine Or.inr ⟨hr, Or.inr (Or.inr ⟨hfresh _, h2, c, hc, rfl, h1, h3⟩)⟩
  newborn_unestablished := by
    intro s t c' hc' hnew
    by_cases ht : t = Magnitude.zero
    · subst ht
      rw [Executor.minimal_run_zero] at hc'
      exact absurd ⟨c', hc', rfl, rfl⟩ hnew
    · rw [Executor.minimal_run_pos ht] at hc'
      rcases (s.push a).grow_new fresh hc' with hold | ⟨c, _, _, _, _, _, hc'eq⟩
      · exact absurd ⟨c', hold, rfl, rfl⟩ hnew
      · subst hc'eq; rfl
  eventually_grows := by
    intro s r hboth hres _
    obtain ⟨τ, hτ⟩ := (Magnitude.exists_pos : ∃ x : T, Magnitude.zero < x)
    have hτ0 : τ ≠ Magnitude.zero := Magnitude.ne_zero_of_pos hτ
    have h0 := hboth Magnitude.zero
    rw [Executor.minimal_run_zero] at h0
    obtain ⟨hr, c, hc, ht, hs, hi⟩ := h0
    obtain ⟨c₀, hc₀, hg⟩ := (s.push a).grow_grows fresh
      ⟨c, hc, hs, ht ▸ hr, hi⟩ hres
    refine ⟨τ, c₀.child (fresh s.network), ?_, ?_⟩
    · rw [Executor.minimal_run_pos hτ0, hg]
      simp only [MachineState.growWith, List.mem_append, List.mem_singleton]
      exact Or.inr rfl
    · rintro ⟨c₁, hc₁, _, htgt⟩
      exact hfresh s.network ⟨c₁, hc₁, Or.inr htgt⟩
  trace_builds := by
    intro s t r _ _; rw [Executor.minimal_trace]; exact Magnitude.le_refl _
  trace_fades := by
    intro s t r _ _; rw [Executor.minimal_trace]; exact Magnitude.le_refl _
  modulation_real := by
    intro s t r h; rw [Executor.minimal_modulation] at h; exact Or.inl h
  learning_applied := by
    intro s t c hc _
    exact ⟨c, Executor.minimal_mem t s hc, ⟨rfl, rfl⟩,
      fun _ => Magnitude.le_refl _, fun _ => Magnitude.le_refl _⟩
  conflict_builds_inhibition := by
    intro s t c hc _
    exact ⟨c, Executor.minimal_mem t s hc, ⟨rfl, rfl⟩, fun _ _ _ => Magnitude.le_refl _⟩
  excitation_real := by
    intro s t r h
    by_cases ht : t = Magnitude.zero
    · subst ht; rw [Executor.minimal_run_zero] at h; exact Or.inl h
    · rw [Executor.minimal_run_pos ht, MachineState.grow_excitation] at h
      rcases MachineState.push_excitation s a r with ⟨hf, _⟩ | ⟨_, e⟩
      · exact Or.inr hf
      · rw [e] at h; exact Or.inl h
  eventually_delivers := by
    intro s c hc hpos _
    obtain ⟨τ, hτ⟩ := (Magnitude.exists_pos : ∃ x : T, Magnitude.zero < x)
    refine ⟨τ, ?_⟩
    rw [Executor.minimal_run_pos (Magnitude.ne_zero_of_pos hτ), MachineState.grow_excitation]
    rcases MachineState.push_excitation s a c.target with ⟨_, e⟩ | ⟨hnf, _⟩
    · rw [e]; exact ha
    · exact absurd ⟨c, hc, rfl, hpos⟩ hnf
  real_paths := by
    intro s t r h
    rw [Executor.minimal_active] at h
    exact ⟨r, h, .refl r⟩

/-- Running twice in a row still only activates things reachable from what was
active at the very start. -/
theorem Executor.Lawful.real_paths_twice {R T M : Type} [Magnitude T] [Magnitude M]
    {E : Executor R T M} (hE : E.Lawful) (s : MachineState R T M) (t u : T) (r : R)
    (h : (E.run u (E.run t s)).active r) :
    ∃ a, s.active a ∧ s.network.Reaches a r := by
  rw [← hE.run_add] at h
  exact hE.real_paths s (t + u) r h
