/-!
# Strengths and time

Strengths and durations are abstract: this file states only the properties the
design needs, and commits to no number system. Concrete models (fractions,
reals, ...) can be plugged in later by proving they satisfy these axioms.

A `Magnitude` is non-negative, totally ordered, addable, with zero at the
bottom, dense (there is always another value between any two), and not
everything is zero. Density is what lets decay approach zero without ever
reaching it.

Durations of **external** (physical) time use the same class: decay happens in
real time whether or not the machine notices. **Experienced** time is not a
number at all; it is the order of the machine's activity (see `Network.lean`).
Whether external time also needs completeness (no gaps, like the reals) is left
until the dynamics need limits.
-/

/-- Abstract non-negative magnitudes: strengths, and durations of time. -/
class Magnitude (M : Type) extends Add M, LE M, LT M where
  zero : M
  -- addition
  add_assoc : ∀ a b c : M, a + b + c = a + (b + c)
  add_comm : ∀ a b : M, a + b = b + a
  zero_add : ∀ a : M, zero + a = a
  -- order
  le_refl : ∀ a : M, a ≤ a
  le_trans : ∀ a b c : M, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : M, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : M, a ≤ b ∨ b ≤ a
  lt_iff : ∀ a b : M, a < b ↔ (a ≤ b ∧ a ≠ b)
  -- how they fit together
  zero_le : ∀ a : M, zero ≤ a
  add_le_add_left : ∀ a b c : M, a ≤ b → c + a ≤ c + b
  dense : ∀ a b : M, a < b → ∃ c, a < c ∧ c < b
  /-- There is something above zero (time can pass; strengths can be real). -/
  exists_pos : ∃ a : M, zero < a

/-- How a connection fades over external time when nothing is happening:
`decay` never reaches zero, so forgetting is fading, not deletion. Each
connection carries its own `Plasticity`. Strengthening and weakening from
activity are not here: they follow the executor's `LearningRule`. -/
structure Plasticity (T M : Type) [Magnitude T] [Magnitude M] where
  decay : T → M → M
  decay_zero : ∀ x : M, decay (Magnitude.zero : T) x = x
  decay_add : ∀ (s t : T) (x : M), decay (s + t) x = decay s (decay t x)
  decay_lt : ∀ (t : T) (x : M),
    (Magnitude.zero : T) < t → (Magnitude.zero : M) < x → decay t x < x
  decay_pos : ∀ (t : T) (x : M),
    (Magnitude.zero : M) < x → (Magnitude.zero : M) < decay t x

/-- Resting for `t` then `s` is the same as resting for `s` then `t`. -/
theorem Plasticity.decay_comm {T M : Type} [Magnitude T] [Magnitude M]
    (p : Plasticity T M) (s t : T) (x : M) :
    p.decay s (p.decay t x) = p.decay t (p.decay s x) := by
  rw [← p.decay_add, Magnitude.add_comm s t, p.decay_add]

/-- The shape of learning from use (after the BCM model), without fixing a curve.

How much a connection changes depends on how strongly its **target responded**,
measured by the target's slow trace of recent activity (like lingering calcium).
Below a crossover point the connection weakens; above it, it strengthens; and the
change slides with the response rather than coming in stages. The crossover point
itself **moves with the target's recent activity**: a busy node is harder to
strengthen, a quiet one easier. That moving threshold is metaplasticity: the rule
changes with history. **Modulation** (like serotonin or dopamine) can also shift
the crossover point, in either direction.

Not captured yet: timing (a push just before the target responds counting more
than one just after), and a requirement that learning actually changes anything
(the do-nothing rule still passes, as `LearningRule.still` shows). -/
structure LearningRule (M : Type) [Magnitude M] where
  /-- The crossover point, given the target's recent activity (its trace) and
  the modulation reaching it. -/
  threshold : M → M → M
  /-- New strength, given current strength, the target's response, and the
  crossover point. -/
  update : M → M → M → M
  /-- Below the crossover point, a connection never grows. -/
  below_weakens : ∀ w y θ : M, y < θ → update w y θ ≤ w
  /-- Above the crossover point, a connection never shrinks. -/
  above_strengthens : ∀ w y θ : M, θ < y → w ≤ update w y θ
  /-- A stronger response never gives less strengthening: the change slides with
  the response, with no stages. -/
  monotone_response : ∀ w y y' θ : M, y ≤ y' → update w y θ ≤ update w y' θ
  /-- The busier a node has been, the higher its crossover point (for the same
  modulation). Modulation may move it either way. -/
  threshold_slides : ∀ h h' m : M, h ≤ h' → threshold h m ≤ threshold h' m
  /-- Learning never deletes: a connection that exists stays above zero. -/
  stays_positive : ∀ w y θ : M, (Magnitude.zero : M) < w →
    (Magnitude.zero : M) < update w y θ

/-- The rule where nothing ever changes. It satisfies the shape, which shows the
shape is consistent, and that it doesn't yet force learning to happen. -/
def LearningRule.still (M : Type) [Magnitude M] : LearningRule M where
  threshold := fun h _ => h
  update := fun w _ _ => w
  below_weakens := fun w _ _ _ => Magnitude.le_refl w
  above_strengthens := fun w _ _ _ => Magnitude.le_refl w
  monotone_response := fun w _ _ _ _ => Magnitude.le_refl w
  threshold_slides := fun _ _ _ h => h
  stays_positive := fun _ _ _ h => h
