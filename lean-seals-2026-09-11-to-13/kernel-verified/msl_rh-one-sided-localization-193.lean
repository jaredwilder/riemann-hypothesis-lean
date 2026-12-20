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

/-- the reflection of a zero of zeta inside the open strip is a zero inside the open strip,
at the mirrored ordinate and the mirrored abscissa. -/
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

theorem msl_rh_one_sided_localization_193 (T : ℝ) (hone : ∀ z : ℂ, riemannZeta z = 0 → |z.im| ≤ T → 0 < z.re → z.re < 1 → z.re ≤ 1/2) : ∀ z : ℂ, riemannZeta z = 0 → |z.im| ≤ T → 0 < z.re → z.re < 1 → z.re = 1/2 := by
  intro z hz0 hzT hz2 hz3
  obtain ⟨h1, h2, h3, h4, h5⟩ := strip_reflect z hz0 hz2 hz3
  have hle : (1 - z).re ≤ 1/2 := hone (1 - z) h1 (by rw [h5]; exact hzT) h2 h3
  rw [h4] at hle
  have hge : z.re ≤ 1/2 := hone z hz0 hzT hz2 hz3
  linarith
