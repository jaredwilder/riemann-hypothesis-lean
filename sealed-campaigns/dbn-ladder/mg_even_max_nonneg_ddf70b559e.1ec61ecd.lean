import Mathlib

theorem mg_even_max_nonneg_ddf70b559e (lam : ℝ) : 0 ≤ max 0 (1 - 4 * lam) := by
  exact Std.left_le_max
