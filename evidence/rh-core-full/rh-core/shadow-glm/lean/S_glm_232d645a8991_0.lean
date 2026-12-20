import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∀ s : ℝ, 0 < s → s < 1 → riemannZeta (s : ℂ) ≠ 0 := by
  intro s hs0 hs1
  have hneg := riemannZeta_neg_of_mem_Ioo s hs0 hs1
  intro h
  rw [h] at hneg
  linarith [hneg.1]

#print axioms check_me
