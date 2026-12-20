import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 ∧ |(2 : ℂ).im| ≤ 0 := by
  refine ⟨riemannZeta_ne_zero_of_one_le_re (by norm_num), ?_⟩
  simp

#print axioms check_me
