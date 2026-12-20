import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H : ℝ) (hH : 1 ≤ H) : 1 ≤ H + Real.exp H * Real.log H := by
  have h1 : 0 ≤ Real.log H := mg_log_nonneg_of_one_le_b03028ecee H hH
  have h2 : H + 1 ≤ Real.exp H := mg_add_one_le_exp_expl_abbcd460f4 H
  linarith

#print axioms check_me
