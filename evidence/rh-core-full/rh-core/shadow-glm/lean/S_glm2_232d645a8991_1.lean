import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∀ s : ℝ, 0 < s → s < 1 → riemannZeta (s : ℂ) ≠ 0 := by
  intro s hs0 hs1 hz
  have h := riemannZeta_neg_of_mem_Ioo s hs0 hs1
  rw [hz] at h
  exact absurd h.1 (by simp [hz])

#print axioms check_me
