import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 2 ≤ x) : 0 < x * Real.log x := by
  exact mul_pos (lt_of_lt_of_le (by norm_num) hx) (Real.log_pos (lt_of_lt_of_le (by norm_num) hx))

#print axioms check_me
