import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H K : ℝ) (hH : 1 ≤ H) (hHK : H ≤ K) : H + Real.exp H * Real.log H ≤ K + Real.exp K * Real.log K := by
  have hpos : 0 < H := by linarith
  have hlog : Real.log H ≤ Real.log K := SeqAttack_landau_oscillation_T_w0L12_lag_log_mono_0 H K hpos hHK
  have hexp : Real.exp H ≤ Real.exp K := SeqAttack_landau_oscillation_T_w0L13_lag_exp_mono_0 H K hHK
  have h0 : 0 ≤ Real.log H := Real.log_nonneg hH
  have h1 : 0 ≤ Real.log K := Real.log_nonneg (hH.trans hHK)
  have hmul : Real.exp H * Real.log H ≤ Real.exp K * Real.log K :=
    mul_le_mul hexp hlog h1 (Real.exp_pos H)
  linarith

#print axioms check_me
