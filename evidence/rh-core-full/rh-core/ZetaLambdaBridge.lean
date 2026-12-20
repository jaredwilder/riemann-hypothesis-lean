import Mathlib

theorem zeta_zero_iff_completed_zero_of_re_pos {s : ℂ} (h : 0 < s.re) :
    riemannZeta s = 0 ↔ completedRiemannZeta s = 0 := by
  have hs : s ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
  have hg : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h
  rw [riemannZeta_def_of_ne_zero hs]
  constructor
  · intro h1
    rcases div_eq_zero_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 hg
  · intro h1
    rw [h1, zero_div]

#print axioms zeta_zero_iff_completed_zero_of_re_pos

theorem completedRiemannZeta_ne_zero_of_one_le_re {s : ℂ} (h : 1 ≤ s.re) :
    completedRiemannZeta s ≠ 0 := by
  intro h0
  have hpos : 0 < s.re := lt_of_lt_of_le zero_lt_one h
  have hz : riemannZeta s = 0 :=
    (zeta_zero_iff_completed_zero_of_re_pos hpos).mpr h0
  exact riemannZeta_ne_zero_of_one_le_re h hz

#print axioms completedRiemannZeta_ne_zero_of_one_le_re

-- Mathlib's RiemannHypothesis (printed by the kernel):
--   ∀ s, riemannZeta s = 0 → (¬∃ n, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2
-- The right-hand side below needs no adaptation: completed zeros all lie in
-- 0 < re < 1 (re ≤ 0 is excluded by the functional equation plus target 2),
-- so the restricted statement is equivalent.

theorem completed_zero_of_zeta_zero {s : ℂ} (hz : riemannZeta s = 0) (hs0 : s ≠ 0)
    (hg : Complex.Gammaℝ s ≠ 0) : completedRiemannZeta s = 0 := by
  rw [riemannZeta_def_of_ne_zero hs0] at hz
  rcases div_eq_zero_iff.mp hz with h2 | h2
  · exact h2
  · exact absurd h2 hg

theorem riemannHypothesis_iff_completed :
    RiemannHypothesis ↔
      ∀ s : ℂ, completedRiemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := by
  unfold RiemannHypothesis
  constructor
  · intro H s hΛ h0 h1
    have hz : riemannZeta s = 0 := (zeta_zero_iff_completed_zero_of_re_pos h0).mpr hΛ
    have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have h' := congrArg Complex.re hn
      simp at h'
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hne1 : s ≠ 1 := by
      intro h
      rw [h, Complex.one_re] at h1
      exact lt_irrefl _ h1
    exact H s hz hnt hne1
  · intro R s hz hnt _
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [riemannZeta_zero] at hz
      norm_num at hz
    have hg : Complex.Gammaℝ s ≠ 0 := by
      intro hg0
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg0
      cases n with
      | zero => exact hs0 (by rw [hn]; simp)
      | succ k => exact hnt ⟨k, by rw [hn]; push_cast; ring⟩
    have hΛ : completedRiemannZeta s = 0 := completed_zero_of_zeta_zero hz hs0 hg
    have hre_lt : s.re < 1 := by
      by_contra hc
      push_neg at hc
      exact riemannZeta_ne_zero_of_one_le_re hc hz
    have hre_pos : 0 < s.re := by
      by_contra hc
      push_neg at hc
      have hΛ1 : completedRiemannZeta (1 - s) = 0 := by
        rw [completedRiemannZeta_one_sub]
        exact hΛ
      have hge : 1 ≤ (1 - s).re := by
        rw [Complex.sub_re, Complex.one_re]
        linarith
      exact completedRiemannZeta_ne_zero_of_one_le_re hge hΛ1
    exact R s hΛ hre_pos hre_lt

#print axioms riemannHypothesis_iff_completed
