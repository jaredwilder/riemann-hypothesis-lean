import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 2 ≤ x) : 0 < x * Real.log x := by
  exact mul_pos (by linarith [show (0:ℝ) < x from lt_of_le_of_lt zero_le_two hx]) (Real.log_pos (by linarith))

#print axioms check_me
