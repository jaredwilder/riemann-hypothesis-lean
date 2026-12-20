import Mathlib

set_option autoImplicit false

theorem msl_rh_cardinality_jump_150 (a b : Nat) (hne : a ≠ b) : 1 ≤ max a b - min a b := by
  rcases Nat.lt_or_ge a b with h | h
  · simp [Nat.max_def, Nat.min_def]; omega
  · have : b < a := lt_of_le_of_ne h (Ne.symm hne)
    simp [Nat.max_def, Nat.min_def]; omega
