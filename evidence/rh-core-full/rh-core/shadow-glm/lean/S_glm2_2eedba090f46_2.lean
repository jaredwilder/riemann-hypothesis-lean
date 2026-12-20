import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (t : ℝ) : 0 ≤ 2 + 2 * Real.cos t := by
  have h : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := mg_pyth_sin_cos_367f39e568 t
  have h2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := mg_cos_double_identity_adaf1e18d8 t
  nlinarith [sq_nonneg (Real.sin t)]

#print axioms check_me
