import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 ∧ |(2 : ℂ).im| ≤ 0 := by
  ⟨riemannZeta_ne_zero_of_one_le_re (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re), by simp⟩

#print axioms check_me
