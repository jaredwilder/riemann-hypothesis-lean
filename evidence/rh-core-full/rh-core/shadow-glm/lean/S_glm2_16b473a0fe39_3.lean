import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
  calc Real.log (4 * Real.pi) = Real.log 4 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_pos.ne'
  _ = Real.log 2 + Real.log 2 + Real.log Real.pi := by
    rw [show (4 : ℝ) = 2 * 2 from by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  _ = 2 * Real.log 2 + Real.log Real.pi := by ring

#print axioms check_me
