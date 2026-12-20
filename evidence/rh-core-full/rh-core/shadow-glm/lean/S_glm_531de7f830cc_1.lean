import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 2 ≤ x) : 0 < x * Real.log x := by
  have h1 : 0 < x := lt_of_le_of_lt (by norm_num) hx
  have h2 : 0 < Real.log x := Real.log_pos h1
  exact mul_pos h1 h2

#print axioms check_me
