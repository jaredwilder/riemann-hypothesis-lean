import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H K : ℝ) (hH : 1 ≤ H) (hHK : H ≤ K) : H + Real.exp H * Real.log H ≤ K + Real.exp K * Real.log K := by
  have hpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have h2 : Real.log H ≤ Real.log K := Real.log_le_log hpos (le_trans hpos hHK)
  have h3 : Real.exp H ≤ Real.exp K := Real.exp_le_exp.mpr hHK
  have h4 : 0 ≤ Real.log H := Real.log_nonneg hH
  calc H + Real.exp H * Real.log H
      ≤ K + Real.exp H * Real.log H := by nlinarith [hHK]
    _ ≤ K + Real.exp K * Real.log K := by
        exact add_le_add_left (mul_le_mul' h3 (le_trans h4 h2)) K

#print axioms check_me
