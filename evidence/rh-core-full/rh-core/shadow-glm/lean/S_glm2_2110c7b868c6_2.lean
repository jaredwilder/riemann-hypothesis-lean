import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H K : ℝ) (hH : 1 ≤ H) (hHK : H ≤ K) : H + Real.exp H * Real.log H ≤ K + Real.exp K * Real.log K := by
  have h1 : Real.log H ≤ Real.log K := Real.log_le_log (by linarith) hHK
  have h2 : Real.exp H ≤ Real.exp K := Real.exp_le_exp.mpr hHK
  have hK : 1 ≤ K := le_trans hH hHK
  calc H + Real.exp H * Real.log H
      ≤ K + Real.exp H * Real.log H := add_le_add_right hHK _
    _ ≤ K + Real.exp H * Real.log K :=
        add_le_add_left (mul_le_mul_of_nonneg_left h1 (Real.exp_pos H).le) K
    _ ≤ K + Real.exp K * Real.log K :=
        add_le_add_left (mul_le_mul_of_nonneg_left h2 (Real.log_nonneg hK)) K

#print axioms check_me
