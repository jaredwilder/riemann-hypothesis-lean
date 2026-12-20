import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 2 ≤ x) : 0 < x * Real.log x := by
  have h1 : (1:ℝ) < x := by linarith
  exact mul_pos (by linarith) (Real.log_pos h1)

#print axioms check_me
