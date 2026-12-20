import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 2 * Real.pi ≤ T) : 0 ≤ T * Real.log (T / (2 * Real.pi)) := by
  have hT0 : (0:ℝ) ≤ T := le_trans le_of_lt Real.pi_pos hT
  have h1 : (1:ℝ) ≤ T / (2 * Real.pi) := by
    rw [one_le_div_iff (by positivity : (0:ℝ) < 2 * Real.pi)]
    linarith
  exact mul_nonneg hT0 (Real.log_nonneg h1)

#print axioms check_me
