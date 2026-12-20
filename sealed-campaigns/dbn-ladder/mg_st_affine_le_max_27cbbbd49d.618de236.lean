import Mathlib

theorem mg_st_affine_le_max_27cbbbd49d (lam : ℝ) : 1 - 2 * lam ≤ max 0 (1 - 2 * lam) := by
  exact Std.right_le_max
