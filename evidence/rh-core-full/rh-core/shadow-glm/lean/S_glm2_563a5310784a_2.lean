import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H : ℝ) (hH : 1 ≤ H) : 1 ≤ H + Real.exp H * Real.log H := by
  have h1 : 0 ≤ Real.log H := mg_log_nonneg_of_one_le_b03028ecee H hH
  have h2 : 0 ≤ Real.exp H := le_of_lt (Real.exp_pos H)
  have h3 : 0 ≤ Real.exp H * Real.log H := mul_nonneg h2 h1
  linarith

#print axioms check_me
