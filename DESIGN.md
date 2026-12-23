# Design notes

A record of the decisions behind this project, so they don't get lost or
undone by accident. Each Lean file also starts with a short explanation.

## What this is

An **online dialetheic learner**: a machine that takes in its environment
continuously, never "finishes" a computation in the classical sense, and holds
contradictions instead of resolving them.

The Lean code is the **specification of a declarative language** for that
machine, not the machine itself. The language says what can be formed from what;
the runtime (the network) is the part that actually holds contradictions, and it
learns how to search through what the language allows. Specifying the language in
a classical tool like Lean is ordinary language design, not a classical account of
truth.

The long-term aim: under a time budget, the learner can produce structures that
are outside what its starting point could derive, and that are valued by an
external judge, which a learner forced to stay consistent could not produce in
the same time.

## Updating from a zip

Run `just unzip`. It picks the newest `chaotic-computation*.zip` from the repo root
or `~/Downloads` (so numbered downloads like `chaotic-computation (3).zip` work), or
takes a path: `just unzip some.zip`. It never touches `.git` or `.lake`, never
deletes project files, lists any `.lean` files the zip doesn't have, removes the zip
it used, and runs `lake build`. Zips are ignored by git.

## Layout

- `Syntax/` — statements (`Formula`) and what can be formed from what (`Derives`).
  Knows nothing about truth.
- `Semantics/` — what a snapshot means in the language's terms (`Situation`, `Reads`).
- `Dynamics/` — the learning machine: abstract strengths and time, plasticity, the network.
- `Soundness.lean` — connects what the logic can form to what the machine can reach.
- `Executor.lean` — the contract any executor (anything that runs the language)
  must satisfy. It doesn't pick a firing rule.
- `Observation.lean` — a debugging lens for viewing the machine in the language's
  terms. The logic does not live here, and contradictions do not come from here.

## The rule: every layer can hold "both"

Contradiction is not a reading painted on top of a classical machine. Each layer
that carries content can hold "both" by itself:

| Layer | How it holds "both" | Where |
|---|---|---|
| Truth values | `both` is one of the three labels | `Tribool` |
| Proof rules | A and "not A" together never explode | `Derives` (no-explosion proof pending) |
| Readings | a self-excluding statement reads as both, contained | `liar_contained` |
| Connections | one connection can be strongly excitatory and inhibitory at once | `Connection` |
| The machine | a node, or a whole path, active while something active inhibits it | `Network.Both`, `Network.PathBoth` |
| The lens | can't hide the machine's "both"; with one-to-one descriptions, can't invent one | `Lens.*` and `PathLens.*` faithfulness theorems |
| Growth | new nodes born next to nodes in a both state, and required eventually | `growth_justified`, `eventually_grows` |

Two layers carry no claims at all, so "both" does not apply to them: magnitudes
(quantities, not statements) and external time (physics). Lean itself is the
tool used to describe the machine, not a layer of it.

## The logic

- **Truth values:** true, false, both. No "neither": when nothing about a statement
  is present, there is no reading at all. "No information" is an input, not a value.
- **Labels describe; the machine holds.** The network never uses truth labels. Labels
  describe what is present, but contradictions themselves are in the machine
  (`Network.Both`), not in how anyone reads it.
- **Resources, in order (Lambek).** Assumptions are used once (no contraction, which
  blocks Curry's paradox), never thrown away (no weakening), and never reordered (no
  exchange). Two if-thens, `impR` and `impL`.
- **L, not L\*.** Nothing can be formed from nothing. The genome supplies the starting
  point.
- **Connectives:** `prod` (together, in order), `choice` (you pick), `plus` (not your pick).
- **Negation by exclusion.** "Not A" means something that excludes A is present.
  Exclusion need not be mutual, "not not A" is not A, and self-exclusion can arise
  (in emergent things, like the liar). There is no rule for using "not A", and no
  explosion.
- **No par.** The fourth linear-logic connective is defined through a negation that
  flips cleanly; this negation doesn't, and `prod`/`choice`/`plus` cover conjunction.
- **Negation and order.** In the proof rules, order plays no part in negation: a
  compound is its own thing, so "not" never needs pushing inside one. When reading
  chains, exclusion runs earlier-to-later; reaching back only happens through an actual
  feedback path, which costs resources like any other step.
- **Possible vs actual.** `Derives` says what *could* be formed. A snapshot says what
  *is* present. A compound needs its parts to form, but once formed it can be present
  on its own (pattern completion).

## The machine

- **Strength comes from activity** (Hebbian, BCM-shaped), not correctness. Wrong rules
  can be learned.
- **Strengths and time are abstract** (axioms first, number systems later).
- **Two times.** External time is physics: numeric, commutative, continuous (dense
  for now). Experienced time is not a number: it is the order of activity. Combining
  inputs at a node should follow experienced order, so it need not be commutative
  (single dendrites are sensitive to input order).
- **"Both" is in the machine.** A node is in a both state when it is active while
  something active inhibits it, at the same moment. A long viewing window that blurs
  an oscillation into "both" is a weaker, observer-level claim.
- **Nodes are opaque; meaning belongs to paths.** The network knows nothing about the
  language. Describing single nodes is a debugging lens; proper descriptions belong to
  paths of activation, read in order.
- **Paths follow real excitatory connections**, may revisit nodes (loops, where the
  liar lives), and their order is experienced time. Inhibition contributes all along a
  path: any node a path has reached can inhibit another path (as with interneurons,
  feedforward inhibition and branching axons). It is still paid for, because a node
  only inhibits once activation has reached it. Node-level "both" is the one-node case of
  path-level "both".
- **The lens is passive and tied down.** It never changes the machine, never treats a
  negation as an activity, and reads exclusion only where real inhibition exists.
- **No netting.** A node's excitatory and inhibitory drives are kept as two separate
  quantities, and `Magnitude` has no subtraction, so an executor written for every kind
  of magnitude cannot cancel them out by subtracting.
- **Conflict always takes time.** Inhibition can silence a node, as in a brain, but
  never instantly: a node in a both state stays in it for some real stretch of time.
  So no executor can settle excitation against inhibition with a quick comparison
  (excitation as "true", larger wins). Like a losing image in binocular rivalry, a
  conflict fades rather than vanishing.
- **Signals can fizzle; stronger connections fizzle less.** Sending activation costs
  something, so a single push is never guaranteed. If a push got through, it would still
  get through with stronger excitatory connections.
- **Fairness instead of probability.** A connection that keeps being driven can't fizzle
  forever: if its source stays active, its push arrives at some point. No numbers, and no
  view on whether fizzling is random, chaotic or messy. An engine could use real
  randomness, including quantum randomness from a quantum random number generator, and
  still meet the contract.
- **A node's response over time** has three parts, like a neuron's voltage, spikes and
  lingering calcium: its drives (excitation and inhibition, separate), whether it is
  active, and a slow trace of recent activity. Activity builds trace; quiet lets it fade.
- **Three strengths per connection:** excitatory, inhibitory and modulatory. Modulators
  (like serotonin) are just nodes whose outgoing connections are mostly modulatory; they
  tune how targets respond and learn. This is the modulation channel through which
  self-rewriting could emerge.
- **Forgetting and learning are separate.** Each connection's `Plasticity` only fades it
  over external time. Strengthening and weakening come from the learning rule.
- **Learning has a shape, not a formula** (after the BCM model), and every run must
  apply it. How much a connection changes depends on how strongly its target responded: weaker below a crossover point,
  stronger above it, sliding smoothly with no stages. The crossover point moves with the
  target's recent activity (busy nodes are harder to strengthen), which is
  metaplasticity; modulation can shift it either way. Learning never deletes. Each
  engine picks its own curve.
- **Growth is mandatory but unhurried.** If a node stays in a both state and there are
  resources and room, something new grows at some point. Nothing says how soon, so growth
  can become rare and slow (as with age) but never stops for good while conflict lasts. A
  machine with frozen structure, an ordinary fixed network, can't meet the contract.
- **Growth.** Only while there are free resources, and in two ways. *Recruitment*:
  nodes active together can sprout a new connection, the way the brain mostly
  allocates existing cells to new combinations. *Birth from conflict*: a brand-new node
  can appear next to a node in a both state, the way adult-born neurons help keep
  overlapping, interfering experiences apart.
- **Establishment, not stages.** Newborns start at zero maturity: not yet part of the
  mind, deletable if never used (like the many new neurons that die in their first
  weeks). Use raises maturity above zero, and since fading never reaches zero, anything
  ever used can only fade. Nothing in use is ever deleted. This is how deletion stays
  compatible with "nothing is deleted except by damage": what never got established
  was never really there.
- **Conflict builds inhibition.** While both ends of an inhibitory connection are active,
  its inhibition does not shrink.
- **The contract is goal-neutral.** Creativity is this project's aim, but it lives in
  the judge and in engine choices, never in the contract, so others can run the same
  machine toward other objectives.
- **Describing and judging are separate.** The lens describes what the machine does;
  a separate judge (fitness, loss) evaluates it.
- **Decay never reaches zero.** Forgetting is fading and overwriting; deletion only
  happens through damage.
- **No classification.** Each connection has separate excitatory and inhibitory
  strengths. Dale's principle is a pattern to measure, not a rule.
- **Co-use builds excitation; conflict builds inhibition.**
- **Self-modification can emerge but isn't built in.** The substrate must allow
  activity to modulate plasticity elsewhere (like neuromodulation).
- **Memory is a growing network** that reacts to capacity rather than hitting a wall.
- **A program is a body plan for a mind.** Not inputs and outputs, but *couplings*:
  places where the machine touches the world, both ways (enactivism: perception is
  something you do). Plus initial states, a genome for how it grows, and a growth
  schedule (critical periods, how long it learns what). Everything in a program can be
  revised on its own timescale, the genome included, just as neurons pick up their own
  mutations; only the contract, the physics it lives in, is fixed.
- **Experiments are evolutionary:** genomes vary and are selected; the fitness
  function comes from outside the machine.
- **Online.** Input arrives one piece at a time and keeps arriving. Any measure of
  success (mistakes, regret, fitness) is applied by an outside observer; the machine
  itself has no notion of being correct.

## How the pieces map onto a programming language

- `Derives` is the language's meaning: what can be derived from what.
- An **executor** is anything that runs it, like a database engine running SQL. A
  brain, very theoretically, is one executor that evolution landed on; a crude
  simulation could be another. The spec states a contract (`Executor.Lawful`) that
  every executor must meet, and never picks a firing rule.
- The network is the runtime's search strategy: which rules get tried, guided by
  learned strengths.
- Plasticity is the runtime learning how to search.

## Classical vs constructive

Lean's core logic is constructive; classical reasoning only enters through extra
axioms. `#print axioms <name>` shows which a theorem uses. **No theorem in the project
uses classical logic.** Some use `propext` (equivalent statements can be swapped) or
`Quot.sound` (which gives function extensionality: functions that agree everywhere are
equal); neither gives excluded middle.

Two choices keep it that way:

- "No neither" is stated as `Reads.no_gap`: an in-scope statement can never be left
  without a reading. It rules out the gap without computing which reading applies,
  since deciding presence on a continuum isn't always possible.
- The minimal example machine is handed a positive value and a way to check which
  nodes are fed, instead of assuming them.

## Open

1. How path descriptions are re-inferred over time (paths, anchoring and causal
   respect are defined; re-inference is not).
2. Finish the executor contract. So far: inputs are instant events at input nodes,
   external time composes, and activation only travels real paths. Also required now: conflict
   takes time, and stronger connections fizzle less. Learning has a required shape
   and every run must apply it; conflict builds inhibition; nodes keep a trace; modulation
   is real. Fairness rules out a machine where nothing gets through, and a minimal machine
   is proved to meet the whole contract. Growth (recruitment, birth from
   conflict, establishment, resource limits) is in, and mandatory but unhurried; an example
   machine that grows is proved to meet everything. Still needed: **timing** (needs a
   record of when nodes fired); the program's growth schedule; a smoother capacity rule (growth
   slowing as resources shrink, not just stopping at zero); and connecting executors to
   `Soundness` (an executor's runs give the `Reach` relation).
3. Timing in snapshots. Snapshots are built from the machine (`PathLens.snapshot`),
   but for now a path counts as active when all its nodes are active at once; real
   timing comes with the online step.
4. Reuse. Every assumption is used exactly once, so nothing can loop. A constant
   stream of input may be enough to keep the machine running, but activity without
   new input would need controlled reuse, possibly limited by strength (as in
   bounded linear logic).
5. Programs: the syntax for writing one (couplings, initial states, genome, growth
   schedule), and how an executor runs one.
6. The (non-commutative) way inputs combine at a node.
7. A concrete model of `Magnitude`, to run experiments (also needed for concrete
   examples of `Network.Both`).
8. Whether external time needs completeness (likely yes, since activation moves
   continuously).

## Proofs worth adding later

- No explosion in `Derives`: `A` and "not A" never form an unrelated statement.
- That `prod A A` cannot be formed from a single `A` (needs reasoning about all
  possible derivations, not just one attempt).

## Related work

- Zach Weber, *Paradoxes and Inconsistent Mathematics* (2021): dialetheic
  mathematics without contraction.
- Toby Meadows and Zach Weber, "Computation in Non-Classical Foundations?"
  (*Philosophers' Imprint*, 2016): why computation is hard to compare across logics.
- Jeff Polakow, *Ordered Linear Logic and Applications* (CMU PhD thesis, 2001):
  an ordered logic turned into a logic programming language (Olli). The closest
  existing system to `Derives`.
- Howard Blair and V. S. Subrahmanian, "Paraconsistent Logic Programming"
  (*Theoretical Computer Science*, 1989), and Melvin Fitting's work on
  many-valued logic programming.
- Heinrich Wansing, *The Logic of Information Structures* (1993): constructive,
  paraconsistent negation in substructural logics.
- J. Michael Dunn's work on negation as incompatibility.
