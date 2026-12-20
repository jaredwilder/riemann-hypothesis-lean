import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 2 * Real.pi ≤ T) : 0 ≤ T * Real.log (T / (2 * Real.pi)) := by
  exact mul_nonneg (by linarith [Real.pi_pos]) (Real.log_nonneg ((one_le_div (by positivity)).mpr hT))

#print axioms check_me
