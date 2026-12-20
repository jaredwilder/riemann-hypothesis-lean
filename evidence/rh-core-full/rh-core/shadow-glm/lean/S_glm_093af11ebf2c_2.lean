import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a : ℝ) (H : ∀ s : ℂ, a ≤ s.re → s.re < 1 → 0 ≤ s.im → riemannZeta s ≠ 0) : ∀ s : ℂ, a ≤ s.re → s.re < 1 → s.im ≤ 0 → riemannZeta s ≠ 0 := by
  intro s hs hre him
  apply riemannZeta_conj_ne_zero
  exact H (starRingEnd ℂ s) (by simp [Complex.starRingEnd_apply, Complex.conj_re]; omega) (by simp [Complex.starRingEnd_apply, Complex.conj_re]; omega) (by simp [Complex.starRingEnd_apply, Complex.conj_im]; omega)

#print axioms check_me
