import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 2 ≤ x) : 0 < x * Real.log x := by
  have h1 : 1 < x := by linarith [show (1:ℝ) < 2 from by norm_num, hx]
  exact mul_pos (zero_lt_two.trans_le hx) (Real.log_pos h1)

#print axioms check_me
