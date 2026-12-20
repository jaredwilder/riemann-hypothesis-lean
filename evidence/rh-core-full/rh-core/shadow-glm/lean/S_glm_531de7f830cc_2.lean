import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 2 ≤ x) : 0 < x * Real.log x := by
  have hx0 : 0 < x := lt_trans zero_lt_two hx
  exact Real.mul_log_pos hx0 (le_trans (by norm_num) hx)

#print axioms check_me
