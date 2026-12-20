import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
  have h1 : Real.log (4 * Real.pi) = Real.log 4 + Real.log Real.pi := Real.log_mul (by norm_num) Real.pi_pos
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    have : Real.log (2 * 2) = Real.log 2 + Real.log 2 := Real.log_mul (by norm_num) (by norm_num)
    simpa [two_mul] using this
  rw [h1, h2]; ring

#print axioms check_me
