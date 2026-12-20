# Design notes

A record of the decisions behind this project, so they don't get lost or
undone by accident. Each Lean file also starts with a short explanation.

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

## Open

1. What a rule is (`R` is still a blank).
2. Activity: a rule is active when an input relies on it. Directly, or through chains?
3. How a network state produces a snapshot (presence from activity, exclusion from
   inhibition), and how states change, which then defines reachability.
4. The modulation channel; growth under capacity pressure.
5. Whether negation interacts with order; whether par is needed.
6. A concrete model of `Magnitude`, to run experiments.
7. Whether `add_comm` is right for summing inputs; whether time needs completeness.

## Proofs worth adding later

- No explosion in `Derives`: `A` and "not A" never form an unrelated statement.
- That `prod A A` cannot be formed from a single `A` (needs reasoning about all
  possible derivations, not just one attempt).
