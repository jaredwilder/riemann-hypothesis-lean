import Mathlib

theorem mg_even_max_nonneg_0d8a2bf8a0 (lam : ℝ) : 0 ≤ max 0 (1 - 2 * lam) := by
  exact Std.left_le_max
