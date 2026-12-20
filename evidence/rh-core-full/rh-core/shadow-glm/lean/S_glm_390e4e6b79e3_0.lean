import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
  rw [Real.log_mul (by positivity) Real.pi_pos, show ((4:ℝ) = 2 * 2) from rfl, Real.log_mul (by norm_num) Real.two_pos, Real.log_pow (by norm_num : (0:ℝ) < 2)]; ring

#print axioms check_me
