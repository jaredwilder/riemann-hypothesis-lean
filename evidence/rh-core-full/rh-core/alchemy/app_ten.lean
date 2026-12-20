

-- ALCHEMY round 1: RH verified to height 10, conditional only on the band statement G (= conclusion of band_glue_ten).
theorem alch_core_upper_ten
    (G : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → (2:ℝ) ≤ t → t ≤ (10:ℝ) →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0) :
    ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 ≤ s.im → s.im ≤ 10 → riemannZeta s ≠ 0 := by
  intro s h1 h2 h3 h4
  rcases h3.lt_or_eq with h | h
  · rcases le_or_gt s.im 2 with hl | hg
    · exact RC.rc_full_shot_2 s h1 h2 h hl
    · have hz := G s.re s.im (by linarith) (by linarith) (by linarith) h4
      rwa [Complex.re_add_im] at hz
  · have hs : s = ((s.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
    rw [hs]
    exact hreal_of_neg s.re h1 h2

theorem alch_core_abs_ten
    (G : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → (2:ℝ) ≤ t → t ≤ (10:ℝ) →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0) :
    ∀ s : ℂ, 1/2 < s.re → s.re < 1 → |s.im| ≤ 10 → riemannZeta s ≠ 0 := by
  intro s h1 h2 h3
  rcases le_or_gt 0 s.im with him | him
  · exact alch_core_upper_ten G s h1 h2 him (le_trans (le_abs_self _) h3)
  · intro hz
    have hc := riemannZeta_conj_zero hz
    have hn2 := neg_le_abs s.im
    refine alch_core_upper_ten G (starRingEnd ℂ s) (by simpa using h1) (by simpa using h2) ?_ ?_ hc
    · simp; linarith
    · simp; linarith

theorem alch_rh_verified_ten
    (G : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → (2:ℝ) ≤ t → t ≤ (10:ℝ) →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1/2 → |s.im| ≤ 10 → riemannZeta s ≠ 0 := by
  intro s h0 h1 hne h3 hz
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hL : completedRiemannZeta s = 0 := (zeta_zero_iff_completed_zero_of_re_pos h0).mp hz
    have hL1 : completedRiemannZeta (1 - s) = 0 := by
      rw [completedRiemannZeta_one_sub]; exact hL
    have hre : 0 < (1 - s).re := by simp; linarith
    have hz1 := (zeta_zero_iff_completed_zero_of_re_pos hre).mpr hL1
    have him : |(1 - s).im| ≤ 10 := by simpa [abs_neg] using h3
    exact alch_core_abs_ten G (1 - s) (by simp; linarith) (by simp; linarith) him hz1
  · exact alch_core_abs_ten G s hgt h1 h3 hz

#print axioms alch_core_upper_ten
#print axioms alch_core_abs_ten
#print axioms alch_rh_verified_ten
