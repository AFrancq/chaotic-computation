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

structure Plasticity (M : Type) [Magnitude M] where
  grow : M → M
  decay : M → M
  grow_gt : ∀ x : M, x < grow x
  decay_lt : ∀ x : M, (Magnitude.zero : M) < x → decay x < x
  decay_pos : ∀ x : M, (Magnitude.zero : M) < x → (Magnitude.zero : M) < decay x
