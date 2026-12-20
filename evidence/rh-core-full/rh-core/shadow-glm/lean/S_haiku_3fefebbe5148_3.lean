import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 2 * Real.pi ≤ T) : 0 ≤ T * Real.log (T / (2 * Real.pi)) := by
  have hp := Real.pi_pos
  have h1 : 0 ≤ T := by linarith
  have h2 : 1 ≤ T / (2 * Real.pi) := by
    rw [one_le_div (by linarith)]
    exact hT
  exact mul_nonneg h1 (Real.log_nonneg h2)

#print axioms check_me
