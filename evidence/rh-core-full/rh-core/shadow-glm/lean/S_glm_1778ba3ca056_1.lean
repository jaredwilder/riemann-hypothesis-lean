import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 ∧ |(2 : ℂ).im| ≤ 0 := by
  constructor
  · exact riemannZeta_ne_zero_of_one_le_re (by simp)
  · have h : (2 : ℂ).im = 0 := by simp
    simp [h]

#print axioms check_me
