import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
  have h : Real.log (4 * Real.pi) = Real.log 4 + Real.log Real.pi := Real.log_mul (by norm_num) Real.pi_pos
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have h2 : ((2:ℝ) ^ 2) = 4 := by norm_num
    rw [← h2, Real.log_pow (by norm_num : (0:ℝ) < 2)]; ring
  exact by rw [h, h4]; ring

#print axioms check_me
