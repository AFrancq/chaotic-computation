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

## Layout

- `Syntax/` — statements (`Formula`) and what can be formed from what (`Derives`).
  Knows nothing about truth.
- `Semantics/` — how an observer reads a snapshot of the machine (`Situation`, `Reads`).
- `Dynamics/` — the learning machine: abstract strengths and time, plasticity, the network.
- `Soundness.lean` — the only file that connects the logic to the machine.

## The logic

- **Truth values:** true, false, both. No "neither": when nothing about a statement
  is present, there is no reading at all. "No information" is an input, not a value.
- **The logic is interpretation.** The network never uses truth labels. Labels are an
  observer's reading of what is present.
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
- **Possible vs actual.** `Derives` says what *could* be formed. A snapshot says what
  *is* present. A compound needs its parts to form, but once formed it can be present
  on its own (pattern completion).

## The machine

- **Strength comes from use** (Hebbian), not correctness. Wrong rules can be learned.
- **Strengths and time are abstract** (axioms first, number systems later). Time is
  continuous (dense for now); use is an instant event.
- **Decay never reaches zero.** Forgetting is fading and overwriting; deletion only
  happens through damage.
- **No classification.** Each connection has separate excitatory and inhibitory
  strengths. Dale's principle is a pattern to measure, not a rule.
- **Co-use builds excitation; conflict builds inhibition.**
- **Self-modification can emerge but isn't built in.** The substrate must allow
  activity to modulate plasticity elsewhere (like neuromodulation).
- **Memory is a growing network** that reacts to capacity rather than hitting a wall.
- **Experiments are evolutionary:** genomes vary and are selected; the fitness
  function comes from outside the machine.
- **Online.** Input arrives one piece at a time and keeps arriving. Any measure of
  success (mistakes, regret, fitness) is applied by an outside observer; the machine
  itself has no notion of being correct.

## How the pieces map onto a programming language

- `Derives` is the language's meaning: what can be derived from what.
- The network is the runtime's search strategy: which rules get tried, guided by
  learned strengths.
- Plasticity is the runtime learning how to search.

## Classical vs constructive

Lean's core logic is constructive; classical reasoning only enters through extra
axioms. `#print axioms <name>` shows which a theorem uses. As of now, only
`Reads.exists_of_inScope` uses `Classical.choice` (because of `by_cases`).
Everything else uses no axioms, or only `propext` (propositional extensionality),
which does not by itself give excluded middle.

## Open

1. What a rule is (`R` is still a blank). Most likely a clause of the language: a
   formula the machine holds and can use in derivations.
2. One online step: an input arrives, activity flows (a rule is active when
   something relies on it, directly or through chains?), strengths update, and a new
   snapshot results. This is what gives reachability its real meaning.
3. How a network state produces a snapshot (presence from activity, exclusion from
   inhibition).
4. Reuse. Every assumption is used exactly once, so nothing can loop. A constant
   stream of input may be enough to keep the machine running, but activity without
   new input would need controlled reuse, possibly limited by strength (as in
   bounded linear logic).
5. The modulation channel; growth under capacity pressure, including new nodes
   formed from conflicting structures (where novelty would come from).
6. Whether negation interacts with order; whether par is needed.
7. A concrete model of `Magnitude`, to run experiments.
8. Whether `add_comm` is right for summing inputs; whether time needs completeness.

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