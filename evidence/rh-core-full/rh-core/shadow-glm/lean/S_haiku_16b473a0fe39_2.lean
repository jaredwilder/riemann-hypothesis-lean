import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
  rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) Real.pi_ne_zero]; congr 1; rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow] <;> norm_num

#print axioms check_me
