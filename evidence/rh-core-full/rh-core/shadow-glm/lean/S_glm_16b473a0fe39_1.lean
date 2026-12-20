import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
  have h1 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 from by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h2 : Real.log ((4 : ℝ) * Real.pi) = Real.log (4 : ℝ) + Real.log Real.pi := Real.log_mul (by norm_num) Real.pi_pos
  rw [h2, h1]
  ring

#print axioms check_me
