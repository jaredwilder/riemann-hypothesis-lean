import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : Real.log 4 = Real.log (2 * 2) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]; ring
  rw [show ((4:ℝ) * Real.pi = 4 * Real.pi) from rfl, Real.log_mul (by norm_num) Real.pi_pos, h4]; ring

#print axioms check_me
