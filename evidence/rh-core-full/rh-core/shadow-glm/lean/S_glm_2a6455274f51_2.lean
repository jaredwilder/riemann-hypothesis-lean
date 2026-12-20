import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : (3 / 2 : ℝ) ≤ 3 / 2 + Real.exp (3 / 2) * Real.log (3 / 2) := by
  have h2 : (2 / 5 : ℝ) ≤ Real.log (3 / 2) := r6_log_32
  have he : (0 : ℝ) < Real.exp (3 / 2) := Real.exp_pos (3 / 2)
  nlinarith [h2, he]

#print axioms check_me
