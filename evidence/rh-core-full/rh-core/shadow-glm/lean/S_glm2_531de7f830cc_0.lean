import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 2 ≤ x) : 0 < x * Real.log x := by
  have h1 : 1 < x := lt_of_le_of_lt hx (by norm_num)
  exact mul_pos (zero_lt_two.trans_le hx) (Real.log_pos h1)

#print axioms check_me
