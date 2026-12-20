import Mathlib

theorem mg_h0_sq_of_abs_le_e31f0157f6 (y : ℝ) (h : |y| ≤ 1) : y ^ 2 ≤ 1 := by
  exact (sq_le_one_iff_abs_le_one y).mpr h
