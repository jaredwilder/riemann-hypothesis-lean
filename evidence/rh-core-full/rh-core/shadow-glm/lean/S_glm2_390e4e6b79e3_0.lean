import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
  rw [Real.log_mul (by positivity) (Real.pi_pos), Real.log_pow (by norm_num : (2:ℝ) ≠ 0) 2]
  <;> ring_nf
  <;> rw [Real.log_mul (by positivity) (by positivity), Real.log_pow (by norm_num : (2:ℝ) ≠ 0) 2]
  <;> ring

#print axioms check_me
