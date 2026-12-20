import Mathlib

theorem mg_cos_double_identity_adaf1e18d8 (t : ℝ) : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := by
  exact Real.cos_two_mul t
