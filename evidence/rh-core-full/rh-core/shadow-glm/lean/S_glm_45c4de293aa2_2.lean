import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (t : ℝ) : 0 ≤ 2 + 2 * Real.cos t := by
  have h : 0 ≤ (1 + Real.cos t) ^ 2 := mg_weil_cos_sq_square_beab469568 t
  nlinarith [h]

#print axioms check_me
