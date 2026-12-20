import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 2 ≤ x) : 0 < x * Real.log x := by
  have h1 : 1 < x := lt_of_lt_of_le one_lt_two hx
  exact mul_pos (zero_lt_two.trans_le hx) (Real.log_pos h1)

#print axioms check_me
