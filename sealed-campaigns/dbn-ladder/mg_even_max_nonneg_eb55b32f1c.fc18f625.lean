import Mathlib

theorem mg_even_max_nonneg_eb55b32f1c (lam : ℝ) : 0 ≤ max 0 (1 - 1 * lam) := by
  exact Std.left_le_max
