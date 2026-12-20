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

theorem Plasticity.decay_comm {T M : Type} [Magnitude T] [Magnitude M]
    (p : Plasticity T M) (s t : T) (x : M) :
    p.decay s (p.decay t x) = p.decay t (p.decay s x) := by
  rw [← p.decay_add, Magnitude.add_comm s t, p.decay_add]
