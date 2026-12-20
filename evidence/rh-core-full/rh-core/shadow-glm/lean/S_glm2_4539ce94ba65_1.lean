import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H K : ℝ) (hH : 1 ≤ H) (hHK : H ≤ K) : H + Real.exp H * Real.log H ≤ K + Real.exp K * Real.log K := by
  have hpos : 0 < H := lt_of_le_of_neg? := by linarith [hH] -- placeholder removed
  have hpos : 0 < H := by linarith
  have hlog : Real.log H ≤ Real.log K := Real.log_le_log hpos hHK
  have hexp : Real.exp H ≤ Real.exp K := Real.exp_le_exp.mpr hHK
  have h0 : 0 ≤ Real.log H := Real.log_nonneg hH
  have h1 : 0 ≤ Real.log K := Real.log_nonneg (hH.trans hHK)
  have hmul : Real.exp H * Real.log H ≤ Real.exp K * Real.log K :=
    mul_le_mul hexp hlog h1 (Real.exp_pos H)
  linarith

#print axioms check_me
