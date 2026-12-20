import Mathlib

theorem mg_st_affine_le_max_980d565432 (lam : ℝ) : 1 - 4 * lam ≤ max 0 (1 - 4 * lam) := by
  exact Std.right_le_max
