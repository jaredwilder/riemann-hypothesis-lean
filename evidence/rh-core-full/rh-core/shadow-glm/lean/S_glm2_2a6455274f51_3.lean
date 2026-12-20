import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : (3 / 2 : ℝ) ≤ 3 / 2 + Real.exp (3 / 2) * Real.log (3 / 2) := by
  have hlog : (2 / 5 : ℝ) ≤ Real.log (3 / 2 : ℝ) := r6_log_32
  have hp : 0 < Real.exp (3 / 2 : ℝ) := Real.exp_pos (3 / 2 : ℝ)
  have h : 0 < Real.exp (3 / 2 : ℝ) * Real.log (3 / 2 : ℝ) :=
    mul_pos hp (by linarith)
  linarith

#print axioms check_me
