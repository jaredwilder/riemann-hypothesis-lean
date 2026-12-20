import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
  have e1 : (4 : ℝ) = 2 * 2 := by norm_num
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.log_mul hp.le h2.le, e1, Real.log_mul h2.le h2.le]
  ring

#print axioms check_me
