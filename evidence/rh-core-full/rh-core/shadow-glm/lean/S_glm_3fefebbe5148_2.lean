import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 2 * Real.pi ≤ T) : 0 ≤ T * Real.log (T / (2 * Real.pi)) := by
  have hT0 : (0:ℝ) ≤ T := le_trans (le_of_lt Real.pi_pos) hT
  have h1 : (1:ℝ) ≤ T / (2 * Real.pi) := by
    have : (2 * Real.pi) * 1 ≤ (2 * Real.pi) * (T / (2 * Real.pi)) := by
      rw [mul_one, mul_div_cancel₀ (by positivity : (2 * Real.pi) ≠ 0)]
      exact hT
    simpa using this
  exact mul_nonneg hT0 (mg_log_nonneg_of_one_le_b03028ecee _ h1)

#print axioms check_me
