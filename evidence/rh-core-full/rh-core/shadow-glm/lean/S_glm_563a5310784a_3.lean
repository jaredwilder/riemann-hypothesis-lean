import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H : ℝ) (hH : 1 ≤ H) : 1 ≤ H + Real.exp H * Real.log H := by
  have hlog : 0 ≤ Real.log H := Real.log_nonneg_of_one_le H hH
  have hexp : 0 ≤ Real.exp H := le_of_lt (Real.exp_pos H)
  have := mul_nonneg hexp hlog
  linarith

#print axioms check_me
