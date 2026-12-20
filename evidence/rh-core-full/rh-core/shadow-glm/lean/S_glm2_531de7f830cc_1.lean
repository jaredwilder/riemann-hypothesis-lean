import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 2 ≤ x) : 0 < x * Real.log x := by
  have h1 : 1 < x := by omega
  exact mul_pos (by norm_num) (Real.log_pos h1)

#print axioms check_me
