import Mathlib

theorem mg_st_affine_le_max_db50a588ca (lam : ℝ) : 1 - 1 * lam ≤ max 0 (1 - 1 * lam) := by
  exact Std.right_le_max
