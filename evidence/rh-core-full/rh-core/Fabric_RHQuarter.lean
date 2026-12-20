import Mathlib

lemma conjA_cpow_aux (n : ℕ) (s : ℂ) :
    (1 : ℂ) / (n : ℂ) ^ (starRingEnd ℂ s) = starRingEnd ℂ (1 / (n : ℂ) ^ s) := by
  have hx : ((n : ℂ)).arg ≠ Real.pi := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp]
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  rw [Complex.cpow_conj _ _ hx, Complex.conj_natCast, map_div₀, map_one]

lemma conjA_zeta_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  have hs' : 1 < (starRingEnd ℂ s).re := by simpa using hs
  rw [zeta_eq_tsum_one_div_nat_cpow hs, zeta_eq_tsum_one_div_nat_cpow hs', Complex.conj_tsum]
  apply tsum_congr
  intro n
  exact conjA_cpow_aux n s

lemma conjA_conj_ne_one {s : ℂ} (hs : s ≠ 1) : starRingEnd ℂ s ≠ 1 := by
  intro h
  apply hs
  simpa using congrArg (starRingEnd ℂ) h

lemma conjA_diff (s : ℂ) (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) s := by
  have h1 := (differentiableAt_riemannZeta (conjA_conj_ne_one hs)).conj_conj
  rw [Complex.conj_conj] at h1
  exact h1

lemma conjA_analytic :
    AnalyticOnNhd ℂ (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) {1}ᶜ := by
  have hd : DifferentiableOn ℂ (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) {1}ᶜ := by
    intro s hs
    exact (conjA_diff s (Set.mem_compl_singleton_iff.mp hs)).differentiableWithinAt
  exact hd.analyticOnNhd isOpen_compl_singleton

lemma conjA_preconnected : IsPreconnected ({1} : Set ℂ)ᶜ := by
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  exact (isConnected_compl_singleton_of_one_lt_rank hr (1 : ℂ)).isPreconnected

lemma conjA_eventually_eq :
    Filter.EventuallyEq (nhds (2 : ℂ))
      (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) riemannZeta := by
  have hev : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
    (Complex.continuous_re.tendsto (2 : ℂ)).eventually
      (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
  filter_upwards [hev] with z hz
  have hzc := conjA_zeta_of_one_lt hz
  show starRingEnd ℂ (riemannZeta (starRingEnd ℂ z)) = riemannZeta z
  rw [hzc, Complex.conj_conj]

lemma conjA_off_one (s : ℂ) (hs : s ≠ 1) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  have hg : AnalyticOnNhd ℂ riemannZeta {1}ᶜ :=
    differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton
  have hEq : Set.EqOn (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) riemannZeta
      ({1} : Set ℂ)ᶜ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq conjA_analytic hg conjA_preconnected
      (show (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ by norm_num) conjA_eventually_eq
  have h2 : starRingEnd ℂ (riemannZeta (starRingEnd ℂ s)) = riemannZeta s :=
    hEq (Set.mem_compl_singleton_iff.mpr hs)
  have := congrArg (starRingEnd ℂ) h2
  rwa [Complex.conj_conj] at this

lemma conjA_zeta_one_real :
    starRingEnd ℂ (riemannZeta 1) = riemannZeta 1 := by
  have hlog : Complex.log (4 * (Real.pi : ℂ)) = ((Real.log (4 * Real.pi) : ℝ) : ℂ) := by
    have h4 : (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h4]
    exact (Complex.ofReal_log (x := 4 * Real.pi) (by positivity)).symm
  rw [riemannZeta_one, hlog]
  rw [map_div₀, map_sub, Complex.conj_ofReal, Complex.conj_ofReal, map_ofNat]

theorem riemannZeta_conj (s : ℂ) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  by_cases hs : s = 1
  · subst hs
    rw [map_one]
    exact conjA_zeta_one_real.symm
  · exact conjA_off_one s hs

#print axioms riemannZeta_conj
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

theorem riemannZeta_conj_zero {s : ℂ} (h : riemannZeta s = 0) :
    riemannZeta (starRingEnd ℂ s) = 0 := by
  rw [riemannZeta_conj, h, map_zero]

theorem rh_iff_upper_closed :
    RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → riemannZeta s ≠ 0 := by
  constructor
  · intro H s h1 h2 _ hz
    have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have h' := congrArg Complex.re hn
      simp at h'
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hne1 : s ≠ 1 := by
      intro h
      rw [h, Complex.one_re] at h2
      exact lt_irrefl _ h2
    have := H s hz hnt hne1
    linarith
  · intro Q
    have L : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → s.re < 1 → False := by
      intro s hz h1 h2
      by_cases him : 0 ≤ s.im
      · exact Q s h1 h2 him hz
      · push_neg at him
        have hc := riemannZeta_conj_zero hz
        refine Q (starRingEnd ℂ s) ?_ ?_ ?_ hc
        · simpa using h1
        · simpa using h2
        · simp; linarith
    rw [riemannHypothesis_iff_completed]
    intro s hΛ h0 h1
    by_contra hne
    have hz : riemannZeta s = 0 := (zeta_zero_iff_completed_zero_of_re_pos h0).mpr hΛ
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hΛ1 : completedRiemannZeta (1 - s) = 0 := by
        rw [completedRiemannZeta_one_sub]; exact hΛ
      have hre : 0 < (1 - s).re := by simp; linarith
      have hz1 := (zeta_zero_iff_completed_zero_of_re_pos hre).mpr hΛ1
      exact L (1 - s) hz1 (by simp; linarith) (by simp; linarith)
    · exact L s hz hgt h1

#print axioms rh_iff_upper_closed

theorem rh_imp_quarter (H : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → riemannZeta s ≠ 0 :=
  fun s h1 h2 h3 => rh_iff_upper_closed.mp H s h1 h2 h3.le

#print axioms rh_imp_quarter

theorem rh_iff_quarter_of_real_segment
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → riemannZeta (x : ℂ) ≠ 0) :
    RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → riemannZeta s ≠ 0 := by
  constructor
  · exact rh_imp_quarter
  · intro Q
    rw [rh_iff_upper_closed]
    intro s h1 h2 h3
    rcases h3.lt_or_eq with h | h
    · exact Q s h1 h2 h
    · have : s = ((s.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      rw [this]
      exact hreal s.re h1 h2

#print axioms rh_iff_quarter_of_real_segment
