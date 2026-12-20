import Mathlib

theorem mg_w_cross_bound_966bb4ce98  : ∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  (expose_names; exact two_mul_le_add_sq a b)
