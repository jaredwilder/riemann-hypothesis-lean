import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 2 * Real.pi ≤ T) : 0 ≤ T * Real.log (T / (2 * Real.pi)) := by
  have h1 : 0 ≤ T := by linarith [Real.pi_pos]
  have h2 : 1 ≤ T / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact mul_nonneg h1 (Real.log_nonneg h2)

#print axioms check_me
