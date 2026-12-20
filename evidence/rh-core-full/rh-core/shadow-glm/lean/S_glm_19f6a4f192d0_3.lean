import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 0 ≤ T) : 0 ≤ T * Real.log (T + 1) := by
  rcases lt_or_le T 0 with h | h
  · omega
  exact mul_nonneg h (Real.log_nonneg (by omega))

#print axioms check_me
