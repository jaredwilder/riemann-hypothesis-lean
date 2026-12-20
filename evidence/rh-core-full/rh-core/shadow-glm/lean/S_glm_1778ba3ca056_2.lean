import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 ∧ |(2 : ℂ).im| ≤ 0 := by
  refine ⟨?_, ?_⟩
  · exact riemannZeta_ne_zero_of_one_le_re (by norm_num)
  · have h : (2 : ℂ).im = 0 := by norm_num
    rw [h]
    exact abs_self_le_zero_iff.mp (by norm_num)

#print axioms check_me
