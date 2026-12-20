import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 2 * Real.pi ≤ T) : 0 ≤ T * Real.log (T / (2 * Real.pi)) := by
  apply mul_nonneg
  · linarith [Real.pi_pos]
  · apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_pos]

#print axioms check_me
