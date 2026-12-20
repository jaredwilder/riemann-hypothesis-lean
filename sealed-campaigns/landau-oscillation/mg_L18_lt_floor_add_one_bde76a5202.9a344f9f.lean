import Mathlib

theorem mg_L18_lt_floor_add_one_bde76a5202  : ∀ x : ℝ, x < (⌊x⌋₊ : ℝ) + 1 := by
  (expose_names; exact Nat.lt_floor_add_one x)
