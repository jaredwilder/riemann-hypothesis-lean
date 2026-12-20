import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∀ s : ℝ, 0 < s → s < 1 → riemannZeta (s : ℂ) ≠ 0 := by
  intro s hs0 hs1
  have h := riemannZeta_neg_of_mem_Ioo s hs0 hs1
  exact ne_of_gt (by
    have h2 : (riemannZeta (s : ℂ)).re < 0 := h.1
    rwa [show (riemannZeta (s : ℂ)).re = (riemannZeta (s : ℂ)).re from rfl] at h2)

#print axioms check_me
