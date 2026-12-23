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

/-- How a connection changes: `grow` at each use (an instant event), `decay`
continuously over time. Decay never reaches zero: forgetting is fading, not
deletion. Each connection carries its own `Plasticity`, so changing these maps
is how metaplasticity would work. -/
structure Plasticity (T M : Type) [Magnitude T] [Magnitude M] where
  grow : M → M
  decay : T → M → M
  grow_gt : ∀ x : M, x < grow x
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
