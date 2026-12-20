import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 2 ≤ x) : 0 < x * Real.log x := by
  have h : 0 < x := lt_of_lt_of_le zero_lt_two hx
  have hl : 0 < Real.log x := Real.log_pos h
  exact mul_pos h hl

#print axioms check_me
