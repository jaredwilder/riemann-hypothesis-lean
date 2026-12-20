import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 2 ≤ x) : 0 < x * Real.log x := by
  apply mul_pos
  · linarith
  · exact Real.log_pos (by linarith)

#print axioms check_me
