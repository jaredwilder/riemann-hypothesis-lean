import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_mul (by positivity) Real.pi_ne_zero, Real.log_pow] <;> push_cast <;> ring

#print axioms check_me
