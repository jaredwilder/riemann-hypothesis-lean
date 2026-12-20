import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.log_mul (by norm_num) Real.pi_pos.ne', Real.log_pow (by norm_num)]

#print axioms check_me
