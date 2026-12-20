import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (t : ℝ) : 0 ≤ 2 + 2 * Real.cos t := by
  have h : Real.cos t ^ 2 ≤ 1 := mg_cos_sq_le_one_c9ed6b6ab0 t
  have h2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := mg_cos_double_identity_adaf1e18d8 t
  have h3 : 0 ≤ 2 * Real.cos (2 * t) + 2 := by
    rw [h2]; linarith
  linarith [h3, h2]

#print axioms check_me
