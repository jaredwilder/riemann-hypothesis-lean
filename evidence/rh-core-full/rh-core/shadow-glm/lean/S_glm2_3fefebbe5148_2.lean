import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 2 * Real.pi ≤ T) : 0 ≤ T * Real.log (T / (2 * Real.pi)) := by
  have hpi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have h0 : 0 ≤ T := le_trans (by linarith [Real.pi_pos]) hT
  have h1 : (1:ℝ) ≤ T / (2 * Real.pi) := by
    rw [le_div_iff hpi]
    linarith
  exact mul_nonneg h0 (mg_log_nonneg_of_one_le_b03028ecee (T / (2 * Real.pi)) h1)

#print axioms check_me
