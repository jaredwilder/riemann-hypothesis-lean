import Mathlib

theorem mg_cos_double_angle_5b406d4cf6 (x : ℝ) : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  exact Real.cos_two_mul x
