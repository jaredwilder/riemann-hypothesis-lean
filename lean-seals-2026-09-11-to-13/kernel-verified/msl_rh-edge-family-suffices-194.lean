import Mathlib

set_option autoImplicit false

theorem strip_agree (s : ℂ) (hre : 0 < s.re) :
    riemannZeta s = 0 ↔ completedRiemannZeta s = 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hre
    simp at hre
  have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hG
  · intro h
    exact Or.inl h

theorem strip_reflect (z : ℂ) (hz0 : riemannZeta z = 0) (hz2 : 0 < z.re) (hz3 : z.re < 1) :
    riemannZeta (1 - z) = 0 ∧ 0 < (1 - z).re ∧ (1 - z).re < 1 ∧ (1 - z).re = 1 - z.re
      ∧ |(1 - z).im| = |z.im| := by
  have hcz : completedRiemannZeta z = 0 := (strip_agree z hz2).mp hz0
  have hc1 : completedRiemannZeta (1 - z) = 0 := by
    rw [completedRiemannZeta_one_sub]; exact hcz
  have hre1 : (1 - z).re = 1 - z.re := by simp
  have hre2 : 0 < (1 - z).re := by rw [hre1]; linarith
  refine ⟨(strip_agree (1 - z) hre2).mpr hc1, hre2, ?_, hre1, ?_⟩
  · rw [hre1]; linarith
  · have : (1 - z).im = -z.im := by simp
    rw [this, abs_neg]

theorem msl_rh_edge_family_suffices_194 (T : ℝ) (hedge : ∀ a : ℝ, 1/2 < a → ∀ z : ℂ, riemannZeta z = 0 → |z.im| ≤ T → 0 < z.re → z.re < 1 → z.re ≤ a) : ∀ z : ℂ, riemannZeta z = 0 → |z.im| ≤ T → 0 < z.re → z.re < 1 → z.re = 1/2 := by
  intro z hz0 hzT hz2 hz3
  have hone : ∀ w : ℂ, riemannZeta w = 0 → |w.im| ≤ T → 0 < w.re → w.re < 1 → w.re ≤ 1/2 := by
    intro w hw0 hwT hw2 hw3
    by_contra hcon
    push_neg at hcon
    have ha1 : (1:ℝ)/2 < (1/2 + w.re) / 2 := by linarith
    have ha2 : ((1/2 + w.re) / 2 : ℝ) < w.re := by linarith
    have := hedge ((1/2 + w.re) / 2) ha1 w hw0 hwT hw2 hw3
    linarith
  obtain ⟨h1, h2, h3, h4, h5⟩ := strip_reflect z hz0 hz2 hz3
  have hle : (1 - z).re ≤ 1/2 := hone (1 - z) h1 (by rw [h5]; exact hzT) h2 h3
  rw [h4] at hle
  have hge : z.re ≤ 1/2 := hone z hz0 hzT hz2 hz3
  linarith
