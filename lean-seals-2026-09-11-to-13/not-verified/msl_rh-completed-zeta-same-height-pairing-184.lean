import Mathlib

set_option autoImplicit false

theorem msl_rh_completed_zeta_same_height_pairing_184 (s : ℂ) (h : completedRiemannZeta s = 0) : completedRiemannZeta (1 - (starRingEnd ℂ) s) = 0 ∧ (1 - (starRingEnd ℂ) s).im = s.im ∧ (1 - (starRingEnd ℂ) s).re = 1 - s.re := by
  refine ⟨?_, by simp, by simp⟩
  rw [completedRiemannZeta_one_sub, completedRiemannZeta_conj, h, map_zero]
