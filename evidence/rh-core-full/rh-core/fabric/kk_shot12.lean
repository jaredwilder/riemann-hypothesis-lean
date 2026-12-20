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


theorem completedRiemannZeta_ne_zero_of_one_le_re {s : ℂ} (h : 1 ≤ s.re) :
    completedRiemannZeta s ≠ 0 := by
  intro h0
  have hpos : 0 < s.re := lt_of_lt_of_le zero_lt_one h
  have hz : riemannZeta s = 0 :=
    (zeta_zero_iff_completed_zero_of_re_pos hpos).mpr h0
  exact riemannZeta_ne_zero_of_one_le_re h hz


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


theorem rh_imp_quarter (H : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → riemannZeta s ≠ 0 :=
  fun s h1 h2 h3 => rh_iff_upper_closed.mp H s h1 h2 h3.le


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


open Filter Topology

theorem zeta_zero_free_band (T : ℝ) :
    ∃ δ > 0, ∀ s : ℂ, |s.im| ≤ T → 1 - δ ≤ s.re → riemannZeta s ≠ 0 := by
  set K : Set ℂ := {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} with hK
  have hZ : (K ∩ riemannZetaZeros).Finite := by
    apply IsCompact.inter_riemannZetaZeros_finite
    have hb : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1 + |T|, fun s hs => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨h0, h1, h2⟩ := hs
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ 1 + |T| := by
          have : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
          have : |s.im| ≤ |T| := le_trans h2 (le_abs_self T)
          linarith
    have hc : IsClosed K := by
      refine IsClosed.inter (isClosed_le continuous_const Complex.continuous_re) ?_
      refine IsClosed.inter (isClosed_le Complex.continuous_re continuous_const) ?_
      exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    exact Metric.isCompact_of_isClosed_isBounded hc hb
  have hev : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z ∈ K ∩ riemannZetaZeros, z.re < 1 - δ := by
    rw [hZ.eventually_all]
    intro z hz
    have hz1 : z.re < 1 := by
      by_contra h
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz.2
    have : ∀ᶠ δ in 𝓝 (0:ℝ), δ < 1 - z.re := gt_mem_nhds (by linarith)
    filter_upwards [nhdsWithin_le_nhds this] with δ hδ
    linarith
  have hev2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  obtain ⟨δ, ⟨hδ, hδ1⟩, hpos⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  refine ⟨δ, hpos, fun s hs hre hzero => ?_⟩
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hzero
  · have hmem : s ∈ K ∩ riemannZetaZeros := by
      refine ⟨⟨?_, le_of_lt (not_le.mp h1), hs⟩, hzero⟩
      have : (0:ℝ) < δ := hpos
      linarith
    have := hδ s hmem
    linarith


theorem rh_iff_quarter_outside_band
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → riemannZeta (x : ℂ) ≠ 0) (T : ℝ) :
    ∃ δ > 0, (RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → (s.re < 1 - δ ∨ T < s.im) →
        riemannZeta s ≠ 0) := by
  obtain ⟨δ, hδ, hband⟩ := zeta_zero_free_band T
  refine ⟨δ, hδ, ?_⟩
  rw [rh_iff_quarter_of_real_segment hreal]
  constructor
  · intro Q s h1 h2 h3 _
    exact Q s h1 h2 h3
  · intro Q s h1 h2 h3
    by_cases hc : s.re < 1 - δ ∨ T < s.im
    · exact Q s h1 h2 h3 hc
    · push Not at hc
      exact hband s (by rw [abs_of_pos h3]; exact hc.2) hc.1


open Complex

theorem eta_pair_bound (s : ℂ) (hs : 0 < s.re) (a : ℝ) (ha : 0 < a) :
    ‖((a + 1 : ℝ) : ℂ) ^ (-s) - ((a : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
  have key := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => ((t : ℂ)) ^ (-s)) (f' := fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1))
    (C := ‖s‖ * a ^ (-(s.re + 1))) (a := a) (b := a + 1) ?_ ?_ (a + 1) ⟨by linarith, le_rfl⟩
  · simpa using key
  · intro t ht
    have htp : 0 < t := lt_of_lt_of_le ha ht.1
    have h := (Complex.hasStrictDerivAt_cpow_const (c := -s)
      (Complex.ofReal_mem_slitPlane.2 htp)).hasDerivAt.comp_ofReal
    exact h.hasDerivWithinAt
  · intro t ht
    have htp : 0 < t := lt_of_lt_of_le ha ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htp]
    gcongr
    have : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)


noncomputable def etaT (k : ℕ) (s : ℂ) : ℂ :=
  (((2 * k + 1 : ℝ)) : ℂ) ^ (-s) - (((2 * k + 1 : ℝ) + 1 : ℝ) : ℂ) ^ (-s)

noncomputable def etaP (s : ℂ) : ℂ := ∑' k : ℕ, etaT k s

theorem etaT_bound (s : ℂ) (δ R : ℝ) (hδ : 0 < δ) (hs : δ < s.re) (hR : ‖s‖ < R) (k : ℕ) :
    ‖etaT k s‖ ≤ R * ((k : ℝ) + 1) ^ (-(δ + 1)) := by
  have hk : (0:ℝ) < 2 * k + 1 := by positivity
  have h1 := eta_pair_bound s (by linarith) (2 * k + 1) hk
  unfold etaT
  rw [norm_sub_rev]
  refine h1.trans ?_
  have e1 : (2 * (k:ℝ) + 1) ^ (-(s.re + 1)) ≤ (2 * (k:ℝ) + 1) ^ (-(δ + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
  have e2 : (2 * (k:ℝ) + 1) ^ (-(δ + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
  have hp : 0 ≤ (2 * (k:ℝ) + 1) ^ (-(s.re + 1)) := by positivity
  calc ‖s‖ * (2 * (k:ℝ) + 1) ^ (-(s.re + 1)) ≤ R * (2 * (k:ℝ) + 1) ^ (-(s.re + 1)) := by
        gcongr
    _ ≤ R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
        have : 0 ≤ R := le_trans (norm_nonneg _) hR.le
        gcongr; exact e1.trans e2

theorem etaT_summable_bound (δ R : ℝ) (hδ : 0 < δ) :
    Summable (fun k : ℕ => R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
  apply Summable.mul_left
  have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
  have := (summable_nat_add_iff 1).2 h
  simpa using this

theorem etaP_differentiableOn : DifferentiableOn ℂ etaP {s : ℂ | 0 < s.re} := by
  intro z hz
  simp only [Set.mem_setOf_eq] at hz
  set δ := z.re / 2
  set R := ‖z‖ + 1
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < R}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U := ⟨by simp only [δ]; linarith, by simp only [R]; linarith⟩
  have hd : DifferentiableOn ℂ etaP U := by
    apply differentiableOn_tsum_of_summable_norm (etaT_summable_bound δ R (by simp only [δ]; linarith))
    · intro k s _
      unfold etaT
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by
          have : (0:ℝ) < 2 * k + 1 := by positivity
          exact_mod_cast this.ne'))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by
          have : (0:ℝ) < 2 * k + 1 + 1 := by positivity
          exact_mod_cast this.ne'))
    · exact hU
    · intro k s hs
      exact etaT_bound s δ R (by simp only [δ]; linarith) hs.1 hs.2 k
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt


theorem etaP_eq_of_one_lt (s : ℂ) (hs : 1 < s.re) :
    etaP s = (1 - (2:ℂ) ^ (1 - s)) * riemannZeta s := by
  set f : ℕ → ℂ := fun n => 1 / (n : ℂ) ^ s with hfdef
  have hs0 : s ≠ 0 := by
    rintro rfl; simp at hs; linarith
  have hf : Summable f := Complex.summable_one_div_nat_cpow.2 hs
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_cpow hs
  have heven : ∀ k : ℕ, f (2 * k) = (2:ℂ) ^ (-s) * f k := by
    intro k
    simp only [hfdef]
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Complex.cpow_neg]
    simp only [Nat.cast_ofNat, one_div]
    ring
  have hE : Summable (fun k => f (2 * k)) := hf.comp_injective (fun a b h => by simpa using h)
  have hO : Summable (fun k => f (2 * k + 1)) := hf.comp_injective (fun a b h => by simpa using h)
  have hsplit := tsum_even_add_odd hE hO
  have hEsum : ∑' k, f (2 * k) = (2:ℂ) ^ (-s) * riemannZeta s := by
    rw [hz, ← tsum_mul_left]
    exact tsum_congr heven
  have hf0 : f (2 * 0) = 0 := by
    simp [hfdef, Complex.zero_cpow hs0]
  have hshift : ∑' k, f (2 * (k + 1)) = ∑' k, f (2 * k) := by
    have := (hE.tsum_eq_zero_add)
    rw [hf0, zero_add] at this
    exact this.symm
  have hE1 : Summable (fun k => f (2 * (k + 1))) := (summable_nat_add_iff 1).2 hE
  have hT : ∀ k : ℕ, etaT k s = f (2 * k + 1) - f (2 * (k + 1)) := by
    intro k
    have e1 : ((2 * (k:ℝ) + 1 : ℝ) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; ring
    have e2 : (((2 * (k:ℝ) + 1) + 1 : ℝ) : ℂ) = ((2 * (k + 1) : ℕ) : ℂ) := by push_cast; ring
    unfold etaT
    rw [e1, e2, Complex.cpow_neg, Complex.cpow_neg]
    simp [hfdef]
  have hP : etaP s = ∑' k, f (2 * k + 1) - ∑' k, f (2 * (k + 1)) := by
    unfold etaP
    rw [← hO.tsum_sub hE1]
    exact tsum_congr (fun k => hT k)
  have h2 : (2:ℂ) ^ (1 - s) = 2 * (2:ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [hP, hshift, h2]
  linear_combination hsplit - 2 * hEsum - hz


theorem halfplane_ne_one_preconnected : IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  have hA : IsPreconnected {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected)
  have hB : IsPreconnected {z : ℂ | 0 < z.re ∧ z.im < 0} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected)
  have hC : IsPreconnected {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  have hD : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hCA := hC.union (1/2 + Complex.I) (by norm_num) (by norm_num) hA
  have hCAB := hCA.union (1/2 - Complex.I) (Or.inl (by norm_num)) (by norm_num) hB
  have hall := hCAB.union (2 + Complex.I) (by simp only [Set.mem_union, Set.mem_setOf_eq]; norm_num) (by norm_num) hD
  convert hall using 1
  ext z
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_union]
  constructor
  · rintro ⟨h0, h1⟩
    rcases lt_trichotomy z.re 1 with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨h0, h⟩))
    · rcases lt_trichotomy z.im 0 with i | i | i
      · exact Or.inl (Or.inr ⟨h0, i⟩)
      · exact absurd (Complex.ext (by simpa using h) (by simpa using i)) h1
      · exact Or.inl (Or.inl (Or.inr ⟨h0, i⟩))
    · exact Or.inr h
  · rintro (((⟨h0, h⟩ | ⟨h0, h⟩) | ⟨h0, h⟩) | h)
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩

theorem etaP_eq_zeta (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    etaP s = (1 - (2:ℂ) ^ (1 - s)) * riemannZeta s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hf : AnalyticOnNhd ℂ etaP ({s : ℂ | 0 < s.re} \ {1}) :=
    (etaP_differentiableOn.mono Set.diff_subset).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun s => (1 - (2:ℂ) ^ (1 - s)) * riemannZeta s)
      ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have d1 : DifferentiableAt ℂ (fun s : ℂ => (2:ℂ) ^ (1 - s)) z :=
      (differentiableAt_const (1:ℂ) |>.sub differentiableAt_id).const_cpow (Or.inl (by norm_num))
    exact ((differentiableAt_const (1:ℂ)).sub d1 |>.mul (differentiableAt_riemannZeta hz1)).differentiableWithinAt
  have hev : Filter.EventuallyEq (nhds (2:ℂ)) etaP (fun s => (1 - (2:ℂ) ^ (1 - s)) * riemannZeta s) := by
    have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto (2 : ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
    filter_upwards [this] with z hz
    exact etaP_eq_of_one_lt z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg halfplane_ne_one_preconnected
    (show (2:ℂ) ∈ ({s : ℂ | 0 < s.re} \ {1}) from ⟨by simp, by norm_num⟩) hev ⟨h0, h1⟩


theorem riemannZeta_neg_of_mem_Ioo (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (riemannZeta x).re < 0 ∧ (riemannZeta x).im = 0 := by
  set r : ℕ → ℝ := fun k => (2 * (k:ℝ) + 1) ^ (-x) - ((2 * (k:ℝ) + 1) + 1) ^ (-x) with hr
  have hT : ∀ k : ℕ, etaT k (x:ℂ) = ((r k : ℝ) : ℂ) := by
    intro k
    have a1 : (0:ℝ) ≤ 2 * (k:ℝ) + 1 := by positivity
    have a2 : (0:ℝ) ≤ (2 * (k:ℝ) + 1) + 1 := by positivity
    unfold etaT
    simp only [hr, Complex.ofReal_sub]
    rw [Complex.ofReal_cpow a1, Complex.ofReal_cpow a2]
    simp
  have hrpos : ∀ k : ℕ, 0 < r k := by
    intro k
    have a1 : (0:ℝ) < 2 * (k:ℝ) + 1 := by positivity
    simp only [hr]
    have := Real.rpow_lt_rpow_of_neg a1 (show 2 * (k:ℝ) + 1 < (2 * (k:ℝ) + 1) + 1 by linarith)
      (show -x < 0 by linarith)
    linarith
  have hsumC : Summable (fun k => etaT k (x:ℂ)) := by
    refine Summable.of_norm_bounded (etaT_summable_bound (x/2) (‖(x:ℂ)‖ + 1) (by linarith)) ?_
    intro k
    exact etaT_bound (x:ℂ) (x/2) (‖(x:ℂ)‖ + 1) (by linarith) (by simp; linarith) (by linarith) k
  have hsumR : Summable r := by
    have : Summable (fun k => ((r k : ℝ) : ℂ)) := by simpa [hT] using hsumC
    exact Complex.summable_ofReal.1 this
  have hE : etaP (x:ℂ) = ((∑' k, r k : ℝ) : ℂ) := by
    unfold etaP
    rw [Complex.ofReal_tsum]
    exact tsum_congr hT
  have hepos : 0 < ∑' k, r k := hsumR.tsum_pos (fun k => (hrpos k).le) 0 (hrpos 0)
  have hc : (1:ℝ) < (2:ℝ) ^ (1 - x) := Real.one_lt_rpow (by norm_num) (by linarith)
  have h2 : (2:ℂ) ^ (1 - (x:ℂ)) = (((2:ℝ) ^ (1 - x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num)]
    push_cast; rfl
  have hx1 : (x:ℂ) ≠ 1 := by
    intro e; have := congrArg Complex.re e; simp at this; linarith
  have key := etaP_eq_zeta (x:ℂ) (by simpa using h0) hx1
  rw [hE, h2] at key
  have hcne : (1 - ((2:ℝ) ^ (1 - x) : ℝ) : ℂ) ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp at this; linarith
  have hz : riemannZeta (x:ℂ) = (((∑' k, r k) / (1 - (2:ℝ) ^ (1 - x)) : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff hcne, mul_comm]
    rw [Complex.ofReal_tsum] at key
    exact key.symm
  rw [hz, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨div_neg_of_pos_of_neg hepos (by linarith), rfl⟩


theorem hreal_of_neg (x : ℝ) (h0 : 1 / 2 < x) (h1 : x < 1) : riemannZeta (x : ℂ) ≠ 0 := by
  intro hz
  have := (riemannZeta_neg_of_mem_Ioo x (by linarith) h1).1
  rw [hz] at this
  simp at this

theorem rh_iff_quarter :
    RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → riemannZeta s ≠ 0 :=
  rh_iff_quarter_of_real_segment hreal_of_neg

theorem rh_iff_quarter_outside_band_unconditional (T : ℝ) :
    ∃ δ > 0, (RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → (s.re < 1 - δ ∨ T < s.im) →
        riemannZeta s ≠ 0) :=
  rh_iff_quarter_outside_band hreal_of_neg T


namespace EM
open Complex

noncomputable def emD (a : ℝ) (s : ℂ) : ℂ :=
  (((a:ℝ):ℂ) ^ (1 - s) - (((a + 1 : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) - (((a + 1 : ℝ)) : ℂ) ^ (-s)

theorem emD_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emD a s = s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set F : ℝ → ℂ := fun u => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s) - (u : ℂ) ^ (1 - s) / (1 - s)
  have hF : ∀ x ∈ Set.uIcc a (a+1), HasDerivAt F (-s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have d0 : HasDerivAt (fun u : ℝ => (((u - a : ℝ)) : ℂ)) 1 x := by
      have := ((hasDerivAt_id x).sub_const a).ofReal_comp
      simpa using this
    have := (d0.mul d1).sub (d2.div_const (1 - s))
    convert this using 1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    have e1 : (1 - s - 1) = -s := by ring
    have e2 : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * x := by
      rw [show -s = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]; ring_nf
    rw [e1, e2]
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => -s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  have key : s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) = F a - F (a+1) := by
    linear_combination (-1 : ℂ) * hI
  rw [key]
  simp only [F, emD]
  have : (s - 1) = -(1 - s) := by ring
  rw [this]
  field_simp
  push_cast
  ring_nf

theorem emI_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (u : ℝ) (hu : u ∈ Set.Icc a (a+1)) :
    ‖(((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-(s.re + 1)) := by
  have hup : 0 < u := lt_of_lt_of_le ha hu.1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hu.1])]
  have : (-s - 1).re = -(s.re + 1) := by simp; ring
  rw [this]
  have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
  nlinarith [hu.2]

theorem emD_bound_tele (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => emI_pt a ha s u ⟨hu.1.le, hu.2⟩)) ?_
  · refine hle.trans (le_of_eq ?_)
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
    have : -(s.re + 1) + 1 = -s.re := by ring
    rw [this]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt

theorem emD_bound_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
    (C := a ^ (-(s.re + 1)))
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)) (by
      intro u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      refine (emI_pt a ha s u ⟨hu.1.le, hu.2⟩).trans ?_
      exact Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith))
  refine this.trans (le_of_eq ?_)
  rw [show a + 1 - a = 1 by ring]; simp

open Filter Topology

theorem tele_tsum {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (l : E)
    (hs : Summable (fun n => f n - f (n+1))) (h : Tendsto f atTop (𝓝 l)) :
    ∑' n, (f n - f (n+1)) = f 0 - l := by
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => ∑ i ∈ Finset.range n, (f i - f (i+1))) atTop (𝓝 (f 0 - l)) := by
    simp_rw [Finset.sum_range_sub']; exact tendsto_const_nhds.sub h
  exact tendsto_nhds_unique h1 h2

theorem rpow_tend_zero (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ((N:ℝ) + k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hσ).comp h1

theorem tele_real (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) ∧
    ∑' k : ℕ, (((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) = (N:ℝ) ^ (-σ) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hnn : ∀ k : ℕ, 0 ≤ ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ) := by
    intro k
    have : ((N:ℝ) + (k+1:ℕ)) ^ (-σ) ≤ ((N:ℝ) + k) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    linarith
  have hsum : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    apply summable_of_sum_range_le hnn (c := (N:ℝ) ^ (-σ))
    intro n
    have := Finset.sum_range_sub' (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) n
    rw [this]
    simp only [Nat.cast_zero, add_zero, sub_le_self_iff]
    positivity
  refine ⟨hsum, ?_⟩
  have := tele_tsum (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) 0 hsum (rpow_tend_zero N hN σ hσ)
  simpa using this

noncomputable def emTail (N : ℕ) (s : ℂ) : ℂ := ∑' k : ℕ, emD ((N:ℝ) + k) s

theorem emD_shift_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) (k : ℕ) :
    ‖emD ((N:ℝ) + k) s‖ ≤ ‖s‖ / s.re * (((N:ℝ) + k) ^ (-s.re) - ((N:ℝ) + (k+1:ℕ)) ^ (-s.re)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := emD_bound_tele ((N:ℝ) + k) (by positivity) s hs0 hs
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [show (N:ℝ) + (k + 1) = (N:ℝ) + k + 1 by ring]
  field_simp

theorem emTail_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emD ((N:ℝ) + k) s) :=
  Summable.of_norm_bounded ((tele_real N hN s.re hs0).1.mul_left (‖s‖ / s.re))
    (emD_shift_bound N hN s hs0 hs)

/-- R2: the tail bound. -/
theorem emTail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ ≤ ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum (emD_shift_bound N hN s hs0 hs) (emTail_summable N hN s hs0 hs).norm
    (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

noncomputable def emMain (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) - emTail N s

theorem em_of_one_lt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = emMain N s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hfs : Summable f := by
    have := (Complex.summable_one_div_nat_cpow.2 hs)
    exact (summable_nat_add_iff 1).2 this |>.congr (fun n => by simp [hf])
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsplit := hfs.sum_add_tsum_nat_add N
  set B : ℕ → ℂ := fun k => ((((N:ℝ) + k + 1 : ℝ)) : ℂ) ^ (-s) with hB
  have hBf : ∀ k : ℕ, B k = f (k + N) := by
    intro k
    simp only [hB, hf]
    rw [Complex.cpow_neg]; push_cast; rw [one_div]; ring_nf
  have hBs : Summable B := ((summable_nat_add_iff N).2 hfs).congr (fun k => (hBf k).symm)
  set g : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (1 - s) / (s - 1) with hg
  have hD : ∀ k : ℕ, emD ((N:ℝ) + k) s = (g k - g (k+1)) - B k := by
    intro k
    simp only [emD, hg, hB]
    push_cast
    rw [sub_div]; ring_nf
  have hDs := emTail_summable N hN s hs0 hs1
  have hAs : Summable (fun k => g k - g (k+1)) :=
    (hDs.add hBs).congr (fun k => by rw [hD k]; ring)
  have hgt : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ k : ℕ, ‖g k‖ = ((N:ℝ) + k) ^ (-(s.re - 1)) / ‖s - 1‖ := by
      intro k
      simp only [hg]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      congr 2; simp
    simp_rw [e]
    have := (rpow_tend_zero N hN (s.re - 1) (by linarith)).div_const ‖s - 1‖
    simpa using this
  have hA := tele_tsum g 0 hAs hgt
  have hT : emTail N s = (∑' k, (g k - g (k+1))) - ∑' k, B k := by
    unfold emTail
    rw [← hAs.tsum_sub hBs]
    exact tsum_congr hD
  have hBsum : ∑' k, B k = ∑' k, f (k + N) := tsum_congr hBf
  unfold emMain
  rw [hT, hA, hBsum, hz]
  simp only [hg, sub_zero]
  push_cast
  simp only [add_zero]
  linear_combination (-1 : ℂ) * hsplit
theorem halfplane_ne_one_preconnected : IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  have hA : IsPreconnected {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected)
  have hB : IsPreconnected {z : ℂ | 0 < z.re ∧ z.im < 0} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected)
  have hC : IsPreconnected {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  have hD : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hCA := hC.union (1/2 + Complex.I) (by norm_num) (by norm_num) hA
  have hCAB := hCA.union (1/2 - Complex.I) (Or.inl (by norm_num)) (by norm_num) hB
  have hall := hCAB.union (2 + Complex.I) (by simp only [Set.mem_union, Set.mem_setOf_eq]; norm_num) (by norm_num) hD
  convert hall using 1
  ext z
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_union]
  constructor
  · rintro ⟨h0, h1⟩
    rcases lt_trichotomy z.re 1 with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨h0, h⟩))
    · rcases lt_trichotomy z.im 0 with i | i | i
      · exact Or.inl (Or.inr ⟨h0, i⟩)
      · exact absurd (Complex.ext (by simpa using h) (by simpa using i)) h1
      · exact Or.inl (Or.inl (Or.inr ⟨h0, i⟩))
    · exact Or.inr h
  · rintro (((⟨h0, h⟩ | ⟨h0, h⟩) | ⟨h0, h⟩) | h)
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩

theorem emTail_diff (N : ℕ) (hN : 1 ≤ N) : DifferentiableOn ℂ (emTail N) ({s : ℂ | 0 < s.re} \ {1}) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  intro z hz
  have hz0 : 0 < z.re := hz.1
  have hz1 : z ≠ 1 := hz.2
  set δ := z.re / 2
  set R := ‖z‖ + 1
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < R} \ {1}
  have hU : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)).sdiff isClosed_singleton
  have hzU : z ∈ U := ⟨⟨by simp only [δ]; linarith, by simp only [R]; linarith⟩, hz1⟩
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : Summable (fun k : ℕ => R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
    apply Summable.mul_left
    have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  have hd : DifferentiableOn ℂ (emTail N) U := by
    apply differentiableOn_tsum_of_summable_norm hsum
    · intro k s hs
      have hs1 : s ≠ 1 := hs.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      have hpos1 : (0:ℝ) < (N:ℝ) + k + 1 := by positivity
      unfold emD
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · refine DifferentiableAt.div ?_ (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hs1)
        · apply DifferentiableAt.sub
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos.ne'))
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos1.ne'))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hpos1.ne'))
    · exact hU
    · intro k s hs
      have hsre : δ < s.re := hs.1.1
      have hR : ‖s‖ < R := hs.1.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      refine (emD_bound_pt ((N:ℝ) + k) hpos s (by linarith) hs.2).trans ?_
      have e1 : ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ ((N:ℝ) + k) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
      have e2 : ((N:ℝ) + k) ^ (-(δ + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hp : 0 ≤ ((N:ℝ) + k) ^ (-(s.re + 1)) := by positivity
      calc ‖s‖ * ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ R * ((N:ℝ) + k) ^ (-(s.re + 1)) := by gcongr
        _ ≤ R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
          have : 0 ≤ R := le_trans (norm_nonneg _) hR.le
          gcongr; exact e1.trans e2
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- R1: first-order Euler–Maclaurin on Re s > 0, s ≠ 1. -/
theorem zeta_euler_maclaurin (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
      - ∑' k : ℕ, emD ((N:ℝ) + k) s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hg : AnalyticOnNhd ℂ (emMain N) ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hN0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have dS : DifferentiableAt ℂ (fun s : ℂ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s) z := by
      apply DifferentiableAt.fun_sum
      intro n _
      apply DifferentiableAt.div (differentiableAt_const _)
      · exact differentiableAt_id.const_cpow (Or.inl (by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'))
      · intro h
        rw [Complex.cpow_eq_zero_iff] at h
        have hn : ((n:ℂ) + 1) ≠ 0 := by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'
        exact hn h.1
    have dP : DifferentiableAt ℂ (fun s : ℂ => (N : ℂ) ^ (1 - s) / (s - 1)) z :=
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hN0)).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hz1)
    have dT : DifferentiableAt ℂ (emTail N) z :=
      (emTail_diff N hN z hz).differentiableAt (hU.mem_nhds hz)
    exact ((dS.add dP).sub dT).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ riemannZeta ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hev : Filter.EventuallyEq (nhds (2:ℂ)) riemannZeta (emMain N) := by
    have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto (2 : ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
    filter_upwards [this] with z hz
    exact em_of_one_lt N hN z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg halfplane_ne_one_preconnected
    (show (2:ℂ) ∈ ({s : ℂ | 0 < s.re} \ {1}) from ⟨by simp, by norm_num⟩) hev ⟨h0, h1⟩

/-- R4: the certified-check criterion. -/
theorem zeta_ne_zero_of_main_gt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ * (N:ℝ) ^ (-s.re) / s.re <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hb := emTail_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) = emTail N s := by
    unfold emTail; linear_combination -e
  rw [this] at h
  linarith

theorem emD_bound_strict (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ < ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at hs0)
  rw [emD_integral a ha s hs, norm_mul]
  apply mul_lt_mul_of_pos_left _ hsn
  have hc1 : ContinuousOn (fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact ((continuousAt_id.sub continuousAt_const).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt
  have hc2 : ContinuousOn (fun u : ℝ => u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]))
    (hc1.intervalIntegrable_of_Icc (by linarith))
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show a < a + 1 by linarith) hc1 hc2
    (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
      nlinarith [hu.2])
    ⟨a, ⟨le_rfl, by linarith⟩, by simp; positivity⟩
  refine lt_of_le_of_lt hle (lt_of_lt_of_le hlt (le_of_eq ?_))
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have : -(s.re + 1) + 1 = -s.re := by ring
  rw [this]
  field_simp
  ring

theorem emTail_bound_strict (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ < ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold emTail
  refine lt_of_le_of_lt (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm) ?_
  have h0 : ‖emD ((N:ℝ) + (0:ℕ)) s‖ <
      ‖s‖ / s.re * (((N:ℝ) + (0:ℕ)) ^ (-s.re) - ((N:ℝ) + (0+1:ℕ)) ^ (-s.re)) := by
    have := emD_bound_strict ((N:ℝ) + (0:ℕ)) (by simp; linarith) s hs0 hs
    refine this.trans_le (le_of_eq ?_)
    push_cast; ring_nf
  refine lt_of_lt_of_le (Summable.tsum_lt_tsum (i := 0) (emD_shift_bound N hN s hs0 hs) h0
    (emTail_summable N hN s hs0 hs).norm (ht.1.mul_left _)) (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

/-- R3 (general form): ζ(s) ≠ 0 when 0 < Re s, s ≠ 1 and ‖s - 1‖ ≤ Re s. -/
theorem zeta_ne_zero_of_norm_sub_one_le (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ ≤ s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_bound_strict 1 le_rfl s h0 h1
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1]
    field_simp
    ring
  rw [hT, norm_div] at hb
  simp at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_lt_div_iff₀ hn1 h0] at hb
  nlinarith

/-- R3 (THE CARVE): a parabola-shaped zero-free region inside Q. -/
theorem zeta_ne_zero_parabola (s : ℂ) (h1 : 1 / 2 < s.re) (h2 : s.re < 1)
    (h3 : s.im ^ 2 ≤ 2 * s.re - 1) : riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_norm_sub_one_le s (by linarith) hs1
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hn := norm_nonneg (s - 1)
  nlinarith

end EM
open Filter Topology in
theorem rh_iff_finite_certificates :
    RiemannHypothesis ↔ ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im →
      ∃ N : ℕ, 1 ≤ N ∧ ‖s‖ * (N:ℝ) ^ (-s.re) / s.re <
        ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)‖ := by
  rw [rh_iff_quarter]
  constructor
  · intro h s h1 h2 h3
    have hs1 : s ≠ 1 := by rintro rfl; simp at h2
    have hσ : 0 < s.re := by linarith
    have hz := h s h1 h2 h3
    set c := ‖riemannZeta s‖ with hc
    have cpos : 0 < c := norm_pos_iff.mpr hz
    have ht : Tendsto (fun N : ℕ => ‖s‖ * (N:ℝ) ^ (-s.re) / s.re) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => (N:ℝ) ^ (-s.re)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hσ).comp tendsto_natCast_atTop_atTop
      simpa using ((h0.const_mul ‖s‖).div_const s.re)
    obtain ⟨N0, hN0⟩ := (ht.eventually (gt_mem_nhds (half_pos cpos))).exists_forall_of_atTop
    set N := max N0 1
    have hN : 1 ≤ N := le_max_right _ _
    have hb : ‖s‖ * (N:ℝ) ^ (-s.re) / s.re < c / 2 := hN0 N (le_max_left _ _)
    refine ⟨N, hN, ?_⟩
    have hem := EM.zeta_euler_maclaurin N hN s hσ hs1
    have htail := EM.emTail_bound N hN s hσ hs1
    set M := ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
    have hM : M = riemannZeta s + EM.emTail N s := by
      rw [hem]; unfold EM.emTail; ring
    have : c - ‖EM.emTail N s‖ ≤ ‖M‖ := by
      rw [hM]
      have := norm_sub_norm_le (riemannZeta s) (-EM.emTail N s)
      rw [norm_neg, sub_neg_eq_add] at this; linarith
    linarith
  · intro h s h1 h2 h3
    have hs1 : s ≠ 1 := by rintro rfl; simp at h2
    obtain ⟨N, hN, hb⟩ := h s h1 h2 h3
    exact EM.zeta_ne_zero_of_main_gt N hN s (by linarith) hs1 hb


namespace RC
open Complex

namespace EM

noncomputable def emD (a : ℝ) (s : ℂ) : ℂ :=
  (((a:ℝ):ℂ) ^ (1 - s) - (((a + 1 : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) - (((a + 1 : ℝ)) : ℂ) ^ (-s)

theorem emD_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emD a s = s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set F : ℝ → ℂ := fun u => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s) - (u : ℂ) ^ (1 - s) / (1 - s)
  have hF : ∀ x ∈ Set.uIcc a (a+1), HasDerivAt F (-s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have d0 : HasDerivAt (fun u : ℝ => (((u - a : ℝ)) : ℂ)) 1 x := by
      have := ((hasDerivAt_id x).sub_const a).ofReal_comp
      simpa using this
    have := (d0.mul d1).sub (d2.div_const (1 - s))
    convert this using 1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    have e1 : (1 - s - 1) = -s := by ring
    have e2 : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * x := by
      rw [show -s = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]; ring_nf
    rw [e1, e2]
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => -s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  have key : s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) = F a - F (a+1) := by
    linear_combination (-1 : ℂ) * hI
  rw [key]
  simp only [F, emD]
  have : (s - 1) = -(1 - s) := by ring
  rw [this]
  field_simp
  push_cast
  ring_nf

theorem emI_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (u : ℝ) (hu : u ∈ Set.Icc a (a+1)) :
    ‖(((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-(s.re + 1)) := by
  have hup : 0 < u := lt_of_lt_of_le ha hu.1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hu.1])]
  have : (-s - 1).re = -(s.re + 1) := by simp; ring
  rw [this]
  have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
  nlinarith [hu.2]

theorem emD_bound_tele (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => emI_pt a ha s u ⟨hu.1.le, hu.2⟩)) ?_
  · refine hle.trans (le_of_eq ?_)
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
    have : -(s.re + 1) + 1 = -s.re := by ring
    rw [this]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt

theorem emD_bound_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
    (C := a ^ (-(s.re + 1)))
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)) (by
      intro u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      refine (emI_pt a ha s u ⟨hu.1.le, hu.2⟩).trans ?_
      exact Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith))
  refine this.trans (le_of_eq ?_)
  rw [show a + 1 - a = 1 by ring]; simp

open Filter Topology

theorem tele_tsum {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (l : E)
    (hs : Summable (fun n => f n - f (n+1))) (h : Tendsto f atTop (𝓝 l)) :
    ∑' n, (f n - f (n+1)) = f 0 - l := by
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => ∑ i ∈ Finset.range n, (f i - f (i+1))) atTop (𝓝 (f 0 - l)) := by
    simp_rw [Finset.sum_range_sub']; exact tendsto_const_nhds.sub h
  exact tendsto_nhds_unique h1 h2

theorem rpow_tend_zero (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ((N:ℝ) + k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hσ).comp h1

theorem tele_real (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) ∧
    ∑' k : ℕ, (((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) = (N:ℝ) ^ (-σ) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hnn : ∀ k : ℕ, 0 ≤ ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ) := by
    intro k
    have : ((N:ℝ) + (k+1:ℕ)) ^ (-σ) ≤ ((N:ℝ) + k) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    linarith
  have hsum : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    apply summable_of_sum_range_le hnn (c := (N:ℝ) ^ (-σ))
    intro n
    have := Finset.sum_range_sub' (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) n
    rw [this]
    simp only [Nat.cast_zero, add_zero, sub_le_self_iff]
    positivity
  refine ⟨hsum, ?_⟩
  have := tele_tsum (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) 0 hsum (rpow_tend_zero N hN σ hσ)
  simpa using this

noncomputable def emTail (N : ℕ) (s : ℂ) : ℂ := ∑' k : ℕ, emD ((N:ℝ) + k) s

theorem emD_shift_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) (k : ℕ) :
    ‖emD ((N:ℝ) + k) s‖ ≤ ‖s‖ / s.re * (((N:ℝ) + k) ^ (-s.re) - ((N:ℝ) + (k+1:ℕ)) ^ (-s.re)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := emD_bound_tele ((N:ℝ) + k) (by positivity) s hs0 hs
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [show (N:ℝ) + (k + 1) = (N:ℝ) + k + 1 by ring]
  field_simp

theorem emTail_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emD ((N:ℝ) + k) s) :=
  Summable.of_norm_bounded ((tele_real N hN s.re hs0).1.mul_left (‖s‖ / s.re))
    (emD_shift_bound N hN s hs0 hs)

/-- R2: the tail bound. -/
theorem emTail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ ≤ ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum (emD_shift_bound N hN s hs0 hs) (emTail_summable N hN s hs0 hs).norm
    (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

noncomputable def emMain (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) - emTail N s

theorem em_of_one_lt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = emMain N s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hfs : Summable f := by
    have := (Complex.summable_one_div_nat_cpow.2 hs)
    exact (summable_nat_add_iff 1).2 this |>.congr (fun n => by simp [hf])
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsplit := hfs.sum_add_tsum_nat_add N
  set B : ℕ → ℂ := fun k => ((((N:ℝ) + k + 1 : ℝ)) : ℂ) ^ (-s) with hB
  have hBf : ∀ k : ℕ, B k = f (k + N) := by
    intro k
    simp only [hB, hf]
    rw [Complex.cpow_neg]; push_cast; rw [one_div]; ring_nf
  have hBs : Summable B := ((summable_nat_add_iff N).2 hfs).congr (fun k => (hBf k).symm)
  set g : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (1 - s) / (s - 1) with hg
  have hD : ∀ k : ℕ, emD ((N:ℝ) + k) s = (g k - g (k+1)) - B k := by
    intro k
    simp only [emD, hg, hB]
    push_cast
    rw [sub_div]; ring_nf
  have hDs := emTail_summable N hN s hs0 hs1
  have hAs : Summable (fun k => g k - g (k+1)) :=
    (hDs.add hBs).congr (fun k => by rw [hD k]; ring)
  have hgt : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ k : ℕ, ‖g k‖ = ((N:ℝ) + k) ^ (-(s.re - 1)) / ‖s - 1‖ := by
      intro k
      simp only [hg]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      congr 2; simp
    simp_rw [e]
    have := (rpow_tend_zero N hN (s.re - 1) (by linarith)).div_const ‖s - 1‖
    simpa using this
  have hA := tele_tsum g 0 hAs hgt
  have hT : emTail N s = (∑' k, (g k - g (k+1))) - ∑' k, B k := by
    unfold emTail
    rw [← hAs.tsum_sub hBs]
    exact tsum_congr hD
  have hBsum : ∑' k, B k = ∑' k, f (k + N) := tsum_congr hBf
  unfold emMain
  rw [hT, hA, hBsum, hz]
  simp only [hg, sub_zero]
  push_cast
  simp only [add_zero]
  linear_combination (-1 : ℂ) * hsplit
theorem halfplane_ne_one_preconnected : IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  have hA : IsPreconnected {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected)
  have hB : IsPreconnected {z : ℂ | 0 < z.re ∧ z.im < 0} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected)
  have hC : IsPreconnected {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  have hD : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hCA := hC.union (1/2 + Complex.I) (by norm_num) (by norm_num) hA
  have hCAB := hCA.union (1/2 - Complex.I) (Or.inl (by norm_num)) (by norm_num) hB
  have hall := hCAB.union (2 + Complex.I) (by simp only [Set.mem_union, Set.mem_setOf_eq]; norm_num) (by norm_num) hD
  convert hall using 1
  ext z
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_union]
  constructor
  · rintro ⟨h0, h1⟩
    rcases lt_trichotomy z.re 1 with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨h0, h⟩))
    · rcases lt_trichotomy z.im 0 with i | i | i
      · exact Or.inl (Or.inr ⟨h0, i⟩)
      · exact absurd (Complex.ext (by simpa using h) (by simpa using i)) h1
      · exact Or.inl (Or.inl (Or.inr ⟨h0, i⟩))
    · exact Or.inr h
  · rintro (((⟨h0, h⟩ | ⟨h0, h⟩) | ⟨h0, h⟩) | h)
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩

theorem emTail_diff (N : ℕ) (hN : 1 ≤ N) : DifferentiableOn ℂ (emTail N) ({s : ℂ | 0 < s.re} \ {1}) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  intro z hz
  have hz0 : 0 < z.re := hz.1
  have hz1 : z ≠ 1 := hz.2
  set δ := z.re / 2
  set R := ‖z‖ + 1
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < R} \ {1}
  have hU : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)).sdiff isClosed_singleton
  have hzU : z ∈ U := ⟨⟨by simp only [δ]; linarith, by simp only [R]; linarith⟩, hz1⟩
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : Summable (fun k : ℕ => R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
    apply Summable.mul_left
    have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  have hd : DifferentiableOn ℂ (emTail N) U := by
    apply differentiableOn_tsum_of_summable_norm hsum
    · intro k s hs
      have hs1 : s ≠ 1 := hs.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      have hpos1 : (0:ℝ) < (N:ℝ) + k + 1 := by positivity
      unfold emD
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · refine DifferentiableAt.div ?_ (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hs1)
        · apply DifferentiableAt.sub
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos.ne'))
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos1.ne'))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hpos1.ne'))
    · exact hU
    · intro k s hs
      have hsre : δ < s.re := hs.1.1
      have hR : ‖s‖ < R := hs.1.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      refine (emD_bound_pt ((N:ℝ) + k) hpos s (by linarith) hs.2).trans ?_
      have e1 : ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ ((N:ℝ) + k) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
      have e2 : ((N:ℝ) + k) ^ (-(δ + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hp : 0 ≤ ((N:ℝ) + k) ^ (-(s.re + 1)) := by positivity
      calc ‖s‖ * ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ R * ((N:ℝ) + k) ^ (-(s.re + 1)) := by gcongr
        _ ≤ R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
          have : 0 ≤ R := le_trans (norm_nonneg _) hR.le
          gcongr; exact e1.trans e2
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- R1: first-order Euler–Maclaurin on Re s > 0, s ≠ 1. -/
theorem zeta_euler_maclaurin (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
      - ∑' k : ℕ, emD ((N:ℝ) + k) s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hg : AnalyticOnNhd ℂ (emMain N) ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hN0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have dS : DifferentiableAt ℂ (fun s : ℂ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s) z := by
      apply DifferentiableAt.fun_sum
      intro n _
      apply DifferentiableAt.div (differentiableAt_const _)
      · exact differentiableAt_id.const_cpow (Or.inl (by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'))
      · intro h
        rw [Complex.cpow_eq_zero_iff] at h
        have hn : ((n:ℂ) + 1) ≠ 0 := by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'
        exact hn h.1
    have dP : DifferentiableAt ℂ (fun s : ℂ => (N : ℂ) ^ (1 - s) / (s - 1)) z :=
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hN0)).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hz1)
    have dT : DifferentiableAt ℂ (emTail N) z :=
      (emTail_diff N hN z hz).differentiableAt (hU.mem_nhds hz)
    exact ((dS.add dP).sub dT).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ riemannZeta ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hev : Filter.EventuallyEq (nhds (2:ℂ)) riemannZeta (emMain N) := by
    have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto (2 : ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
    filter_upwards [this] with z hz
    exact em_of_one_lt N hN z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg halfplane_ne_one_preconnected
    (show (2:ℂ) ∈ ({s : ℂ | 0 < s.re} \ {1}) from ⟨by simp, by norm_num⟩) hev ⟨h0, h1⟩

/-- R4: the certified-check criterion. -/
theorem zeta_ne_zero_of_main_gt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ * (N:ℝ) ^ (-s.re) / s.re <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hb := emTail_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) = emTail N s := by
    unfold emTail; linear_combination -e
  rw [this] at h
  linarith

theorem emD_bound_strict (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ < ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at hs0)
  rw [emD_integral a ha s hs, norm_mul]
  apply mul_lt_mul_of_pos_left _ hsn
  have hc1 : ContinuousOn (fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact ((continuousAt_id.sub continuousAt_const).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt
  have hc2 : ContinuousOn (fun u : ℝ => u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]))
    (hc1.intervalIntegrable_of_Icc (by linarith))
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show a < a + 1 by linarith) hc1 hc2
    (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
      nlinarith [hu.2])
    ⟨a, ⟨le_rfl, by linarith⟩, by simp; positivity⟩
  refine lt_of_le_of_lt hle (lt_of_lt_of_le hlt (le_of_eq ?_))
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have : -(s.re + 1) + 1 = -s.re := by ring
  rw [this]
  field_simp
  ring

theorem emTail_bound_strict (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ < ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold emTail
  refine lt_of_le_of_lt (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm) ?_
  have h0 : ‖emD ((N:ℝ) + (0:ℕ)) s‖ <
      ‖s‖ / s.re * (((N:ℝ) + (0:ℕ)) ^ (-s.re) - ((N:ℝ) + (0+1:ℕ)) ^ (-s.re)) := by
    have := emD_bound_strict ((N:ℝ) + (0:ℕ)) (by simp; linarith) s hs0 hs
    refine this.trans_le (le_of_eq ?_)
    push_cast; ring_nf
  refine lt_of_lt_of_le (Summable.tsum_lt_tsum (i := 0) (emD_shift_bound N hN s hs0 hs) h0
    (emTail_summable N hN s hs0 hs).norm (ht.1.mul_left _)) (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

/-- R3 (general form): ζ(s) ≠ 0 when 0 < Re s, s ≠ 1 and ‖s - 1‖ ≤ Re s. -/
theorem zeta_ne_zero_of_norm_sub_one_le (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ ≤ s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_bound_strict 1 le_rfl s h0 h1
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1]
    field_simp
    ring
  rw [hT, norm_div] at hb
  simp at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_lt_div_iff₀ hn1 h0] at hb
  nlinarith

/-- R3 (THE CARVE): a parabola-shaped zero-free region inside Q. -/
theorem zeta_ne_zero_parabola (s : ℂ) (h1 : 1 / 2 < s.re) (h2 : s.re < 1)
    (h3 : s.im ^ 2 ≤ 2 * s.re - 1) : riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_norm_sub_one_le s (by linarith) hs1
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hn := norm_nonneg (s - 1)
  nlinarith

theorem emD_bound_half (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * (a ^ (-(s.re + 1)) / 2) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * a ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]
      have h1 : u ^ (-(s.re + 1)) ≤ a ^ (-(s.re + 1)) :=
        Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)
      have h2 : 0 ≤ u - a := by linarith [hu.1]
      exact mul_le_mul_of_nonneg_left h1 h2))
    (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _)
  refine hle.trans (le_of_eq ?_)
  have hI : ∫ x in a..(a+1), (x - a) = 1/2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => x)]
    simp [integral_id]
  rw [intervalIntegral.integral_mul_const, hI]
  ring

theorem pgen_tele (σ : ℝ) (hσ : 0 < σ) (n : ℝ) (hn : 1 ≤ n) :
    (n + 1) ^ (-(σ+1)) ≤ (n ^ (-σ) - (n + 1) ^ (-σ)) / σ := by
  have hc : ContinuousOn (fun u : ℝ => u ^ (-(σ+1))) (Set.uIcc n (n+1)) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := by linarith [hu.1]
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show n ≤ n + 1 by linarith)
    (intervalIntegrable_const (c := (n + 1) ^ (-(σ+1)))) hc.intervalIntegrable
    (fun u hu => Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2 (by linarith))
  rw [intervalIntegral.integral_const, integral_rpow (Or.inr ⟨by intro h; linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)] at hmono
  have e : -(σ+1) + 1 = -σ := by ring
  rw [e] at hmono
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hmono
  have e2 : ((n + 1) ^ (-σ) - n ^ (-σ)) / (-σ) = (n ^ (-σ) - (n + 1) ^ (-σ)) / σ := by
    rw [div_neg, ← neg_div, neg_sub]
  linarith

theorem sumgen (σ : ℝ) (hσ : 0 < σ) : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(σ+1))) ∧
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(σ+1)) ≤ 1 + 1 / σ := by
  have hs : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(σ+1))) := by
    have h := (Real.summable_nat_rpow (p := -(σ+1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  refine ⟨hs, ?_⟩
  have ht := tele_real 1 le_rfl σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 1
  have hb : ∀ k : ℕ, ((((k + 1 : ℕ) : ℝ)) + 1) ^ (-(σ+1)) ≤
      1 / σ * ((((1:ℕ):ℝ) + k) ^ (-σ) - (((1:ℕ):ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((1:ℝ) + k) (by linarith)
    have e1 : (((k + 1 : ℕ) : ℝ)) + 1 = (1:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((1:ℕ):ℝ) + (k+1:ℕ)) = (1:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((1:ℕ):ℝ) + k) = (1:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3]
    rw [one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((((k + 1 : ℕ) : ℝ)) + 1) ^ (-(σ+1))) :=
    (summable_nat_add_iff 1).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(σ+1)) = 1 := by simp
  rw [f0]
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hle
  linarith
theorem sumgen2 (σ : ℝ) (hσ : 0 < σ) :
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(σ+1)) ≤ 1 + 2 ^ (-(σ+1)) + 2 ^ (-σ) / σ := by
  have hs := (sumgen σ hσ).1
  have ht := tele_real 2 (by norm_num) σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 2
  have hb : ∀ k : ℕ, ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(σ+1)) ≤
      1 / σ * ((((2:ℕ):ℝ) + k) ^ (-σ) - (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((2:ℝ) + k) (by linarith)
    have e1 : (((k + 2 : ℕ) : ℝ)) + 1 = (2:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((2:ℕ):ℝ) + (k+1:ℕ)) = (2:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((2:ℕ):ℝ) + k) = (2:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3, one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(σ+1))) :=
    (summable_nat_add_iff 2).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(σ+1)) = 1 := by simp
  have f1 : (((1:ℕ):ℝ) + 1) ^ (-(σ+1)) = 2 ^ (-(σ+1)) := by norm_num
  rw [f0, f1]
  have : 1 / σ * ((2:ℕ):ℝ) ^ (-σ) = 2 ^ (-σ) / σ := by push_cast; ring
  linarith
noncomputable def Rr (σ t : ℝ) : ℝ := (σ-1) + (2:ℝ)^(-σ)*((σ+1)*Real.cos (t*Real.log 2) + t*Real.sin (t*Real.log 2))
noncomputable def Ii (σ t : ℝ) : ℝ := t + (2:ℝ)^(-σ)*(t*Real.cos (t*Real.log 2) - (σ+1)*Real.sin (t*Real.log 2))
def CN2 (σ t : ℝ) : Prop := (σ^2+t^2)*((σ-1)^2+t^2)*((2:ℝ)^(-σ))^2 < σ^2*(Rr σ t^2 + Ii σ t^2)

theorem CN2_of_abs (σ t : ℝ) (h : CN2 σ |t|) : CN2 σ t := by
  unfold CN2 Rr Ii at *
  rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1] at h; exact h
  · rw [h1] at h
    simp only [neg_mul, Real.cos_neg, Real.sin_neg, sq_abs, neg_sq] at h ⊢
    nlinarith [h]

theorem w_eq (s : ℂ) : (2:ℂ)^(-s) = ⟨(2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2), -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2))⟩ := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num)]
  have hre : (Complex.log 2).re = Real.log 2 := by
    rw [Complex.log_re]; simp
  have him : (Complex.log 2).im = 0 := by
    rw [Complex.log_im]; simpa using Complex.arg_ofReal_of_nonneg (x := 2) (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Complex.ext
  · simp [Complex.exp_re, hre, him, mul_comm]
  · simp [Complex.exp_im, hre, him, mul_comm]
theorem zeta_ne_zero_N2 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) (hC : CN2 s.re s.im) :
    riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_of_main_gt 2 (by norm_num) s h0 h1
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  set w : ℂ := (2:ℂ)^(-s) with hw
  have h2 : (2:ℂ)^(1-s) = 2*w := by
    rw [hw, Complex.cpow_sub _ _ (by norm_num), Complex.cpow_neg, Complex.cpow_one]; ring
  have h3 : (1:ℂ)/(((1:ℕ):ℂ)+1)^s = w := by
    rw [hw, Complex.cpow_neg]; norm_num
  have hsum : ∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s + ((2:ℕ) : ℂ) ^ (1 - s) / (s - 1)
      = ((s - 1) + w * (s + 1)) / (s - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_ofNat, h2]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one] 
    rw [h3]
    field_simp
    ring
  rw [hsum, norm_div]
  have hwre : w.re = (2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2) := by rw [hw, w_eq]
  have hwim : w.im = -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2)) := by rw [hw, w_eq]
  have hQ : ‖(s - 1) + w * (s + 1)‖^2 = Rr s.re s.im ^2 + Ii s.re s.im ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, hwre, hwim]
    unfold Rr Ii
    ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hun : 0 < ‖s - 1‖ := norm_pos_iff.2 hu
  simp only [Nat.cast_ofNat]
  rw [div_lt_div_iff₀ h0 hun]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  have : (‖s‖ * 2 ^ (-s.re) * ‖s - 1‖)^2 = (s.re^2 + s.im^2) * ((s.re-1)^2 + s.im^2) * ((2:ℝ)^(-s.re))^2 := by
    rw [mul_pow, mul_pow, hs2, hu2]; ring
  rw [this, mul_pow, hQ]
  unfold CN2 at hC
  linarith
theorem two_rpow_lo (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : q^m * 2^k ≤ 1) :
    q ≤ (2:ℝ)^(-((k:ℝ)/m)) := by
  have h2 : (0:ℝ) < 2^k := by positivity
  have e : ((2:ℝ)^(-((k:ℝ)/m)))^m = 1 / 2^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
  have hp : 0 ≤ (2:ℝ)^(-((k:ℝ)/m)) := by positivity
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hp (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : q^m ≤ 1 / 2^k := by rw [le_div_iff₀ h2]; exact h
  linarith

theorem two_rpow_hi (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : 1 ≤ q^m * 2^k) :
    (2:ℝ)^(-((k:ℝ)/m)) ≤ q := by
  have h2 : (0:ℝ) < 2^k := by positivity
  have e : ((2:ℝ)^(-((k:ℝ)/m)))^m = 1 / 2^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hq (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : 1 / 2^k ≤ q^m := by rw [div_le_iff₀ h2]; linarith
  linarith

theorem sqaux (a σ R Iv Rl Il : ℝ) (ha : 0 ≤ a) (h1 : a * Rl ≤ σ * R) (h2 : a * Il ≤ σ * Iv)
    (h3 : 0 ≤ a * Rl) (h4 : 0 ≤ a * Il) : a^2*(Rl^2 + Il^2) ≤ σ^2*(R^2+Iv^2) := by
  have e1 := pow_le_pow_left₀ h3 h1 2
  have e2 := pow_le_pow_left₀ h4 h2 2
  rw [mul_pow] at e1 e2 
  rw [mul_pow] at e1 e2
  nlinarith



theorem emTail_two_half (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail 2 s‖ ≤ ‖s‖ / 2 * ((2:ℝ) ^ (-(s.re+1)) + (2:ℝ) ^ (-s.re) / s.re) := by
  have hS := sumgen s.re h0
  have hS2 := sumgen2 s.re h0
  set f : ℕ → ℝ := fun k => ((k:ℝ) + 1) ^ (-(s.re+1)) with hf
  have hsplit := hS.1.sum_add_tsum_nat_add 1
  have hs1 : Summable (fun k : ℕ => f (k + 1)) := (summable_nat_add_iff 1).2 hS.1
  have hb : ∀ k : ℕ, ‖emD (((2:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * f (k + 1) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((2:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((2:ℕ):ℝ) + k) = (((k+1:ℕ):ℝ) + 1) := by push_cast; ring
    rw [e, hf]
    apply le_of_eq; ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 2 (by norm_num) s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 2 (by norm_num) s h0 hs).norm
    (hs1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have f0 : ∑ i ∈ Finset.range 1, f i = 1 := by simp [hf]
  rw [f0] at hsplit
  have hT : ∑' k : ℕ, f (k + 1) ≤ (2:ℝ) ^ (-(s.re+1)) + (2:ℝ) ^ (-s.re) / s.re := by
    have : ∑' k : ℕ, f k = 1 + ∑' k : ℕ, f (k + 1) := hsplit.symm
    have h2 : ∑' k : ℕ, f k ≤ 1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re := hS2
    linarith
  have hn := norm_nonneg s
  exact mul_le_mul_of_nonneg_left hT (by positivity)

def CH2 (σ t : ℝ) : Prop := (σ^2+t^2)*((σ-1)^2+t^2)*((2:ℝ)^(-σ))^2*(σ+2)^2 < 16*σ^2*(Rr σ t^2 + Ii σ t^2)

theorem zeta_ne_zero_H2 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) (hC : CH2 s.re s.im) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 2 (by norm_num) s h0 h1
  rw [hz] at e
  have hb := emTail_two_half s h0 h1
  have hE : ∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s + ((2:ℕ) : ℂ) ^ (1 - s) / (s - 1) = emTail 2 s := by
    unfold emTail; linear_combination -e
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  set w : ℂ := (2:ℂ)^(-s) with hw
  have h2 : (2:ℂ)^(1-s) = 2*w := by
    rw [hw, Complex.cpow_sub _ _ (by norm_num), Complex.cpow_neg, Complex.cpow_one]; ring
  have h3 : (1:ℂ)/(((1:ℕ):ℂ)+1)^s = w := by
    rw [hw, Complex.cpow_neg]; norm_num
  have hsum : ∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s + ((2:ℕ) : ℂ) ^ (1 - s) / (s - 1)
      = ((s - 1) + w * (s + 1)) / (s - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_ofNat, h2]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one]
    rw [h3]
    field_simp
    ring
  rw [← hE, hsum, norm_div] at hb
  have hwre : w.re = (2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2) := by rw [hw, w_eq]
  have hwim : w.im = -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2)) := by rw [hw, w_eq]
  have hQ : ‖(s - 1) + w * (s + 1)‖^2 = Rr s.re s.im ^2 + Ii s.re s.im ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, hwre, hwim]
    unfold Rr Ii
    ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hun : 0 < ‖s - 1‖ := norm_pos_iff.2 hu
  set r : ℝ := (2:ℝ)^(-s.re) with hr
  have hr2 : (2:ℝ) ^ (-(s.re+1)) = r / 2 := by
    rw [hr, show -(s.re+1) = -s.re + (-1) by ring, Real.rpow_add (by norm_num), Real.rpow_neg_one]; ring
  rw [hr2, div_le_iff₀ hun] at hb
  have hrp : 0 < r := by positivity
  have hK : ‖s‖ / 2 * (r / 2 + r / s.re) * ‖s - 1‖ = ‖s‖ * ‖s - 1‖ * r * (s.re + 2) / (4 * s.re) := by
    field_simp; ring
  rw [hK, le_div_iff₀ (by positivity)] at hb
  have hA : 0 ≤ ‖(s - 1) + w * (s + 1)‖ * (4 * s.re) := by positivity
  have hsq := pow_le_pow_left₀ hA hb 2
  have e1 : (‖s‖ * ‖s - 1‖ * r * (s.re + 2))^2 = (s.re^2+s.im^2)*((s.re-1)^2+s.im^2)*r^2*(s.re+2)^2 := by
    rw [mul_pow, mul_pow, mul_pow, hs2, hu2]
  have e2 : (‖(s - 1) + w * (s + 1)‖ * (4 * s.re))^2 = 16*s.re^2*(Rr s.re s.im ^2 + Ii s.re s.im ^2) := by
    rw [mul_pow, hQ]; ring
  rw [e1, e2] at hsq
  unfold CH2 at hC
  linarith

set_option maxHeartbeats 4000000 in
theorem boxH (a b τ0 τ1 r0 r1 clo elo k Rlo : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hτ0 : 0 ≤ τ0) (hτ : τ0 ≤ τ1) (hτ1 : τ1 ≤ 1)
    (hr0 : 0 < r0) (hr0' : r0 ≤ (2:ℝ)^(-b)) (hr1 : (2:ℝ)^(-a) ≤ r1)
    (hclo : clo ≤ 1 - (τ1*(6932/10000))^2/2) (hclo0 : 0 ≤ clo)
    (helo : elo ≤ τ0^2*(693/1000)*(1 - (τ1*(6932/10000))^2/4)) (helo0 : 0 ≤ elo)
    (hk : k ≤ 1 + r0*clo - (b+1)*r1*(6932/10000)) (hk0 : 0 ≤ k)
    (hR0 : 0 ≤ Rlo) (hR : Rlo ≤ (a-1) + (a+1)*r0*clo + r0*elo)
    (hnum : r1^2*(b^2+τ1^2)*((1-a)^2+τ1^2)*(b+2)^2 < 16*a^2*(Rlo^2 + (τ0*k)^2))
    (σ τ : ℝ) (h1 : a ≤ σ) (h2 : σ ≤ b) (h3 : τ0 ≤ τ) (h4 : τ ≤ τ1) : CH2 σ τ := by
  unfold CH2 Rr Ii
  have hL0 : (693/1000:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL1 : Real.log 2 < 6932/10000 := by have := Real.log_two_lt_d9; linarith
  set L := Real.log 2 with hL
  set r : ℝ := (2:ℝ)^(-σ) with hr
  have hrlo : r0 ≤ r := le_trans hr0' (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hrhi : r ≤ r1 := le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hr1
  have hτpos : 0 ≤ τ := le_trans hτ0 h3
  set x := τ * L with hx
  have hx0 : 0 ≤ x := by positivity
  have hxle : x ≤ τ1 * (6932/10000) := by rw [hx]; nlinarith
  have hx1 : x ≤ 1 := by linarith
  -- cos bound
  have hc : clo ≤ Real.cos x := by
    have := Real.one_sub_sq_div_two_le_cos (x := x)
    have : x^2 ≤ (τ1 * (6932/10000))^2 := by gcongr
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hc1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have hs1 : Real.sin x ≤ x := Real.sin_le hx0
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_gt_three])
  have hs2 : x - x^3/4 ≤ Real.sin x := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (Real.sin_gt_sub_cube h hx1).le
  -- e' = τ sin x lower bound
  have he : elo ≤ τ * Real.sin x := by
    have h5 : τ * (x - x^3/4) ≤ τ * Real.sin x := by gcongr
    have h6 : τ * (x - x^3/4) = τ^2 * L * (1 - x^2/4) := by rw [hx]; ring
    have h7 : x^2 ≤ (τ1 * (6932/10000))^2 := by gcongr
    have h8 : τ0^2 * (693/1000) * (1 - (τ1*(6932/10000))^2/4) ≤ τ^2 * L * (1 - x^2/4) := by
      have hpos : 0 ≤ 1 - (τ1*(6932/10000))^2/4 := by nlinarith
      have : 1 - (τ1*(6932/10000))^2/4 ≤ 1 - x^2/4 := by linarith
      calc τ0^2 * (693/1000) * (1 - (τ1*(6932/10000))^2/4) ≤ τ^2 * L * (1 - (τ1*(6932/10000))^2/4) := by gcongr
        _ ≤ _ := by gcongr
    linarith
  have hR' : Rlo ≤ (σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x) := by
    have hrpos : 0 < r := lt_of_lt_of_le hr0 hrlo
    have e1 : (a+1)*r0*clo ≤ (σ+1)*r*Real.cos x := by
      calc (a+1)*r0*clo ≤ (σ+1)*r*clo := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hrlo hr0.le (by linarith)) hclo0
        _ ≤ (σ+1)*r*Real.cos x := mul_le_mul_of_nonneg_left hc (mul_nonneg (by linarith) hrpos.le)
    have e2 : r0*elo ≤ r*(τ*Real.sin x) := mul_le_mul hrlo he helo0 hrpos.le
    have e3 : (σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x) = (σ-1) + (σ+1)*r*Real.cos x + r*(τ*Real.sin x) := by ring
    rw [e3]; linarith
  have hI' : τ0 * k ≤ τ + r*(τ*Real.cos x - (σ+1)*Real.sin x) := by
    have hrpos0 : 0 < r := lt_of_lt_of_le hr0 hrlo
    have e1 : r0*clo ≤ r*Real.cos x := mul_le_mul hrlo hc hclo0 hrpos0.le
    have hrpos : 0 < r := hrpos0
    have hs1' : 0 < σ + 1 := by linarith
    have e2 : (σ+1)*r*L ≤ (b+1)*r1*(6932/10000) := by
      have a1 : (σ+1)*r ≤ (b+1)*r1 := mul_le_mul (by linarith) hrhi hrpos.le (by linarith)
      have a2 : 0 ≤ (σ+1)*r := by positivity
      calc (σ+1)*r*L ≤ (σ+1)*r*(6932/10000) := mul_le_mul_of_nonneg_left hL1.le a2
        _ ≤ _ := mul_le_mul_of_nonneg_right a1 (by norm_num)
    have e3 : τ * ((σ+1)*r*L) ≥ (σ+1)*r*Real.sin x := by
      have : (σ+1)*r*Real.sin x ≤ (σ+1)*r*x := mul_le_mul_of_nonneg_left hs1 (by positivity)
      have h9 : τ * ((σ+1)*r*L) = (σ+1)*r*x := by rw [hx]; ring
      linarith
    have e4 : τ * k ≤ τ * (1 + r*Real.cos x - (σ+1)*r*L) := by
      apply mul_le_mul_of_nonneg_left _ hτpos; linarith
    have e5 : τ0 * k ≤ τ * k := mul_le_mul_of_nonneg_right h3 hk0
    have e6 : τ * (1 + r*Real.cos x - (σ+1)*r*L) = τ + r*(τ*Real.cos x) - τ * ((σ+1)*r*L) := by ring
    have e7 : r*(τ*Real.cos x - (σ+1)*Real.sin x) = r*(τ*Real.cos x) - (σ+1)*r*Real.sin x := by ring
    rw [e7]; linarith
  have hRq : a * Rlo ≤ σ * ((σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x)) := by
    exact mul_le_mul h1 hR' hR0 (by linarith)
  have hIq : a * (τ0*k) ≤ σ * (τ + r*(τ*Real.cos x - (σ+1)*Real.sin x)) := by
    exact mul_le_mul h1 hI' (mul_nonneg hτ0 hk0) (by linarith)
  have hsq : a^2*(Rlo^2 + (τ0*k)^2) ≤ σ^2 * (((σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x))^2 + (τ + r*(τ*Real.cos x - (σ+1)*Real.sin x))^2) := by
    exact sqaux a σ _ _ Rlo (τ0*k) ha.le hRq hIq (mul_nonneg ha.le hR0) (mul_nonneg ha.le (mul_nonneg hτ0 hk0))
  have hlhs : (σ^2+τ^2)*((σ-1)^2+τ^2)*r^2 ≤ r1^2*(b^2+τ1^2)*((1-a)^2+τ1^2) := by
    have hrpos : 0 < r := lt_of_lt_of_le hr0 hrlo
    have hr' : r^2 ≤ r1^2 := pow_le_pow_left₀ hrpos.le hrhi 2
    have hσ2 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
    have hτ2 : τ^2 ≤ τ1^2 := pow_le_pow_left₀ hτpos h4 2
    have hs3 : (1-σ)^2 ≤ (1-a)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e1 : σ^2+τ^2 ≤ b^2+τ1^2 := by linarith
    have e2 : (σ-1)^2+τ^2 ≤ (1-a)^2+τ1^2 := by nlinarith
    have e0 : 0 ≤ (σ-1)^2+τ^2 := by positivity
    have e00 : 0 ≤ σ^2+τ^2 := by positivity
    calc (σ^2+τ^2)*((σ-1)^2+τ^2)*r^2 ≤ ((b^2+τ1^2)*((1-a)^2+τ1^2))*r1^2 :=
          mul_le_mul (mul_le_mul e1 e2 e0 (by positivity)) hr' (by positivity) (by positivity)
      _ = _ := by ring
  have hb2 : (σ+2)^2 ≤ (b+2)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h5 : (σ^2+τ^2)*((σ-1)^2+τ^2)*r^2*(σ+2)^2 ≤ r1^2*(b^2+τ1^2)*((1-a)^2+τ1^2)*(b+2)^2 :=
    mul_le_mul hlhs hb2 (sq_nonneg _) (by positivity)
  linarith

theorem boxHn (ka kb : ℕ) (τ0 τ1 r0 r1 clo elo k Rlo : ℝ)
    (ha : 0 < ka) (hab : ka ≤ kb) (hb : kb ≤ 64)
    (hτ0 : 0 ≤ τ0) (hτ : τ0 ≤ τ1) (hτ1 : τ1 ≤ 1)
    (hr0 : 0 < r0) (hr1 : 0 < r1) (hr0' : r0^64 * 2^kb ≤ 1) (hr1' : 1 ≤ r1^64 * 2^ka)
    (hclo : clo ≤ 1 - (τ1*(6932/10000))^2/2) (hclo0 : 0 ≤ clo)
    (helo : elo ≤ τ0^2*(693/1000)*(1 - (τ1*(6932/10000))^2/4)) (helo0 : 0 ≤ elo)
    (hk : k ≤ 1 + r0*clo - (((kb:ℝ)/64)+1)*r1*(6932/10000)) (hk0 : 0 ≤ k)
    (hR0 : 0 ≤ Rlo) (hR : Rlo ≤ (((ka:ℝ)/64)-1) + (((ka:ℝ)/64)+1)*r0*clo + r0*elo)
    (hnum : r1^2*((((kb:ℝ)/64))^2+τ1^2)*((1-((ka:ℝ)/64))^2+τ1^2)*(((kb:ℝ)/64)+2)^2 < 16*((ka:ℝ)/64)^2*(Rlo^2 + (τ0*k)^2))
    (σ τ : ℝ) (h1 : (ka:ℝ)/64 ≤ σ) (h2 : σ ≤ (kb:ℝ)/64) (h3 : τ0 ≤ τ) (h4 : τ ≤ τ1) : CH2 σ τ := by
  have hka : (0:ℝ) < ka := by exact_mod_cast ha
  have hkab : (ka:ℝ) ≤ kb := by exact_mod_cast hab
  have hkb : (kb:ℝ) ≤ 64 := by exact_mod_cast hb
  have hlo := two_rpow_lo r0 kb 64 hr0.le (by norm_num) (by exact_mod_cast hr0')
  have hhi := two_rpow_hi r1 ka 64 hr1.le (by norm_num) (by exact_mod_cast hr1')
  exact boxH ((ka:ℝ)/64) ((kb:ℝ)/64) τ0 τ1 r0 r1 clo elo k Rlo (by positivity) (by gcongr) (by rw [div_le_one (by norm_num)]; exact hkb) hτ0 hτ hτ1 hr0 hlo hhi hclo hclo0 helo helo0 hk hk0 hR0 hR hnum σ τ h1 h2 h3 h4
theorem rcs_b0 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : 0 ≤ τ) (h4 : τ ≤ (6/25)) : CH2 σ τ :=
  boxHn 32 40 0 (6/25) (648417/1000000) (707109/1000000) (1232701/1250000) 0 (2107301/2500000) (4591651/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b1 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : 0 ≤ τ) (h4 : τ ≤ (6/25)) : CH2 σ τ :=
  boxHn 40 48 0 (6/25) (594601/1000000) (324211/500000) (1232701/1250000) 0 (3998857/5000000) (1444637/2500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b2 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (6/25) ≤ τ) (h4 : τ ≤ (9/25)) : CH2 σ τ :=
  boxHn 32 40 (6/25) (9/25) (648417/1000000) (707109/1000000) (4844309/5000000) (392953/10000000) (1663407/2000000) (2339097/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b3 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (9/25) ≤ τ) (h4 : τ ≤ (12/25)) : CH2 σ τ :=
  boxHn 32 40 (9/25) (12/25) (648417/1000000) (707109/1000000) (9446433/10000000) (873269/10000000) (4079999/5000000) (1188521/2500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b4 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (6/25) ≤ τ) (h4 : τ ≤ (12/25)) : CH2 σ τ :=
  boxHn 40 48 (6/25) (12/25) (594601/1000000) (324211/500000) (9446433/10000000) (388119/10000000) (7750851/10000000) (5608171/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b5 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ 1) (h3 : 0 ≤ τ) (h4 : τ ≤ (12/25)) : CH2 σ τ :=
  boxHn 48 64 0 (12/25) (249999/500000) (297303/500000) (9446433/10000000) 0 (323979/500000) (1153119/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b6 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (12/25) ≤ τ) (h4 : τ ≤ (3/5)) : CH2 σ τ :=
  boxHn 32 36 (12/25) (3/5) (5417/8000) (707109/1000000) (2283763/2500000) (76381/500000) (8526697/10000000) (5312747/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b7 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (12/25) ≤ τ) (h4 : τ ≤ (3/5)) : CH2 σ τ :=
  boxHn 36 40 (12/25) (3/5) (648417/1000000) (67713/100000) (2283763/2500000) (76381/500000) (518487/625000) (2935363/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b8 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/5) ≤ τ) (h4 : τ ≤ (18/25)) : CH2 σ τ :=
  boxHn 32 36 (3/5) (18/25) (5417/8000) (707109/1000000) (350179/400000) (2339433/10000000) (8268999/10000000) (5475899/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b9 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/5) ≤ τ) (h4 : τ ≤ (18/25)) : CH2 σ τ :=
  boxHn 36 40 (3/5) (18/25) (648417/1000000) (67713/100000) (350179/400000) (2339433/10000000) (8049019/10000000) (3005769/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b10 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (12/25) ≤ τ) (h4 : τ ≤ (18/25)) : CH2 σ τ :=
  boxHn 40 48 (12/25) (18/25) (594601/1000000) (324211/500000) (350179/400000) (1497237/10000000) (1834853/2500000) (1119813/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b11 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (18/25) ≤ τ) (h4 : τ ≤ (39/50)) : CH2 σ τ :=
  boxHn 32 36 (18/25) (39/50) (5417/8000) (707109/1000000) (8538239/10000000) (1664971/5000000) (406129/500000) (5926969/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b12 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (39/50) ≤ τ) (h4 : τ ≤ (21/25)) : CH2 σ τ :=
  boxHn 32 34 (39/50) (21/25) (43247/62500) (707109/1000000) (8304703/10000000) (154353/400000) (4120379/5000000) (1257961/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b13 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (39/50) ≤ τ) (h4 : τ ≤ (21/25)) : CH2 σ τ :=
  boxHn 34 36 (39/50) (21/25) (5417/8000) (691957/1000000) (8304703/10000000) (154353/400000) (4064281/5000000) (3268059/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b14 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (18/25) ≤ τ) (h4 : τ ≤ (21/25)) : CH2 σ τ :=
  boxHn 36 40 (18/25) (21/25) (648417/1000000) (67713/100000) (8304703/10000000) (3287993/10000000) (7757379/10000000) (6170913/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b15 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (21/25) ≤ τ) (h4 : τ ≤ (87/100)) : CH2 σ τ :=
  boxHn 32 34 (21/25) (87/100) (43247/62500) (707109/1000000) (1022681/1250000) (4445189/10000000) (509717/625000) (6567611/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b16 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (87/100) ≤ τ) (h4 : τ ≤ (9/10)) : CH2 σ τ :=
  boxHn 32 34 (87/100) (9/10) (43247/62500) (707109/1000000) (2013467/2500000) (4734913/10000000) (8067193/10000000) (6635667/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b17 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21/25) ≤ τ) (h4 : τ ≤ (9/10)) : CH2 σ τ :=
  boxHn 34 36 (21/25) (9/10) (5417/8000) (691957/1000000) (2013467/2500000) (4413997/10000000) (1989679/2500000) (6651961/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b18 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (9/10) ≤ τ) (h4 : τ ≤ (93/100)) : CH2 σ τ :=
  boxHn 32 33 (9/10) (93/100) (699487/1000000) (707109/1000000) (1980491/2500000) (1257517/2500000) (4056101/5000000) (6830433/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b19 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (9/10) ≤ τ) (h4 : τ ≤ (93/100)) : CH2 σ τ :=
  boxHn 33 34 (9/10) (93/100) (43247/62500) (174873/250000) (1980491/2500000) (1257517/2500000) (8056773/10000000) (3472447/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b20 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (93/100) ≤ τ) (h4 : τ ≤ (189/200)) : CH2 σ τ :=
  boxHn 32 33 (93/100) (189/200) (699487/1000000) (707109/1000000) (785439/1000000) (5350743/10000000) (1612987/2000000) (43649/62500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b21 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (189/200) ≤ τ) (h4 : τ ≤ (381/400)) : CH2 σ τ :=
  boxHn 32 33 (189/200) (381/400) (699487/1000000) (707109/1000000) (7820197/10000000) (68927/125000) (4020509/5000000) (55174/78125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b22 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (381/400) ≤ τ) (h4 : τ ≤ (153/160)) : CH2 σ τ :=
  boxHn 32 33 (381/400) (153/160) (699487/1000000) (707109/1000000) (7803/10000) (5596627/10000000) (2007247/2500000) (7101913/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b23 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (153/160) ≤ τ) (h4 : τ ≤ (1533/1600)) : CH2 σ τ :=
  boxHn 32 33 (153/160) (1533/1600) (699487/1000000) (707109/1000000) (974297/1250000) (5638049/10000000) (2005739/2500000) (7121839/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b24 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1533/1600) ≤ τ) (h4 : τ ≤ (3069/3200)) : CH2 σ τ :=
  boxHn 32 33 (1533/1600) (3069/3200) (699487/1000000) (707109/1000000) (7790057/10000000) (5658807/10000000) (1603987/2000000) (7131827/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b25 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (3069/3200) ≤ τ) (h4 : τ ≤ (6141/6400)) : CH2 σ τ :=
  boxHn 32 33 (3069/3200) (6141/6400) (699487/1000000) (707109/1000000) (973487/1250000) (2834599/5000000) (8018423/10000000) (1784207/2500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b26 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (6141/6400) ≤ τ) (h4 : τ ≤ (24/25)) : CH2 σ τ :=
  boxHn 32 33 (6141/6400) (24/25) (699487/1000000) (707109/1000000) (1557147/2000000) (5674051/10000000) (501057/625000) (1427591/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b27 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (93/100) ≤ τ) (h4 : τ ≤ (24/25)) : CH2 σ τ :=
  boxHn 33 34 (93/100) (24/25) (43247/62500) (174873/250000) (1557147/2000000) (666271/1250000) (7962509/10000000) (87621/125000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b28 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (9/10) ≤ τ) (h4 : τ ≤ (93/100)) : CH2 σ τ :=
  boxHn 34 36 (9/10) (93/100) (5417/8000) (691957/1000000) (1980491/2500000) (1257517/2500000) (39347/50000) (3466177/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b29 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (93/100) ≤ τ) (h4 : τ ≤ (24/25)) : CH2 σ τ :=
  boxHn 34 36 (93/100) (24/25) (5417/8000) (691957/1000000) (1557147/2000000) (666271/1250000) (1944289/2500000) (6994311/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b30 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (21/25) ≤ τ) (h4 : τ ≤ (9/10)) : CH2 σ τ :=
  boxHn 36 40 (21/25) (9/10) (648417/1000000) (67713/100000) (2013467/2500000) (4413997/10000000) (3797367/5000000) (6646899/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b31 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (9/10) ≤ τ) (h4 : τ ≤ (24/25)) : CH2 σ τ :=
  boxHn 36 38 (9/10) (24/25) (82827/125000) (67713/100000) (1557147/2000000) (4991833/10000000) (959763/1250000) (6993531/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b32 (σ τ : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (9/10) ≤ τ) (h4 : τ ≤ (24/25)) : CH2 σ τ :=
  boxHn 38 40 (9/10) (24/25) (648417/1000000) (662621/1000000) (1557147/2000000) (4991833/10000000) (1896077/2500000) (7220181/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b33 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (18/25) ≤ τ) (h4 : τ ≤ (21/25)) : CH2 σ τ :=
  boxHn 40 48 (18/25) (21/25) (594601/1000000) (324211/500000) (8304703/10000000) (3287993/10000000) (7071977/10000000) (6229269/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b34 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (21/25) ≤ τ) (h4 : τ ≤ (24/25)) : CH2 σ τ :=
  boxHn 40 44 (21/25) (24/25) (310463/500000) (324211/500000) (1557147/2000000) (4348441/10000000) (3624643/5000000) (6805903/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b35 (σ τ : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (21/25) ≤ τ) (h4 : τ ≤ (24/25)) : CH2 σ τ :=
  boxHn 44 48 (21/25) (24/25) (594601/1000000) (620931/1000000) (1557147/2000000) (4348441/10000000) (7096891/10000000) (7272709/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b36 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ 1) (h3 : (12/25) ≤ τ) (h4 : τ ≤ (18/25)) : CH2 σ τ :=
  boxHn 48 64 (12/25) (18/25) (249999/500000) (297303/500000) (350179/400000) (1497237/10000000) (3066801/5000000) (4727/8000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b37 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (18/25) ≤ τ) (h4 : τ ≤ (24/25)) : CH2 σ τ :=
  boxHn 48 56 (18/25) (24/25) (545251/1000000) (297303/500000) (1557147/2000000) (3194773/10000000) (1629197/2500000) (6671017/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem rcs_b38 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ 1) (h3 : (18/25) ≤ τ) (h4 : τ ≤ (24/25)) : CH2 σ τ :=
  boxHn 56 64 (18/25) (24/25) (249999/500000) (68157/125000) (1557147/2000000) (3194773/10000000) (3166711/5000000) (7646477/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

set_option maxHeartbeats 8000000 in
theorem rcs (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ 1) (h3 : 0 ≤ τ) (h4 : τ ≤ (24/25)) : CH2 σ τ := by
  rcases le_total τ (12/25) with hh | hh
  · 
    rcases le_total σ (3/4) with hh | hh
    · 
      rcases le_total τ (6/25) with hh | hh
      · 
        rcases le_total σ (5/8) with hh | hh
        · 
          exact rcs_b0 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          exact rcs_b1 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        rcases le_total σ (5/8) with hh | hh
        · 
          rcases le_total τ (9/25) with hh | hh
          · 
            exact rcs_b2 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact rcs_b3 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          exact rcs_b4 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      exact rcs_b5 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
  · 
    rcases le_total σ (3/4) with hh | hh
    · 
      rcases le_total τ (18/25) with hh | hh
      · 
        rcases le_total σ (5/8) with hh | hh
        · 
          rcases le_total τ (3/5) with hh | hh
          · 
            rcases le_total σ (9/16) with hh | hh
            · 
              exact rcs_b6 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcs_b7 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total σ (9/16) with hh | hh
            · 
              exact rcs_b8 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcs_b9 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          exact rcs_b10 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        rcases le_total σ (5/8) with hh | hh
        · 
          rcases le_total τ (21/25) with hh | hh
          · 
            rcases le_total σ (9/16) with hh | hh
            · 
              rcases le_total τ (39/50) with hh | hh
              · 
                exact rcs_b11 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total σ (17/32) with hh | hh
                · 
                  exact rcs_b12 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcs_b13 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcs_b14 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total σ (9/16) with hh | hh
            · 
              rcases le_total τ (9/10) with hh | hh
              · 
                rcases le_total σ (17/32) with hh | hh
                · 
                  rcases le_total τ (87/100) with hh | hh
                  · 
                    exact rcs_b15 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact rcs_b16 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcs_b17 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total σ (17/32) with hh | hh
                · 
                  rcases le_total τ (93/100) with hh | hh
                  · 
                    rcases le_total σ (33/64) with hh | hh
                    · 
                      exact rcs_b18 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      exact rcs_b19 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    rcases le_total σ (33/64) with hh | hh
                    · 
                      rcases le_total τ (189/200) with hh | hh
                      · 
                        exact rcs_b20 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                      · 
                        rcases le_total τ (381/400) with hh | hh
                        · 
                          exact rcs_b21 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                        · 
                          rcases le_total τ (153/160) with hh | hh
                          · 
                            exact rcs_b22 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                          · 
                            rcases le_total τ (1533/1600) with hh | hh
                            · 
                              exact rcs_b23 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                            · 
                              rcases le_total τ (3069/3200) with hh | hh
                              · 
                                exact rcs_b24 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                              · 
                                rcases le_total τ (6141/6400) with hh | hh
                                · 
                                  exact rcs_b25 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                                · 
                                  exact rcs_b26 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      exact rcs_b27 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  rcases le_total τ (93/100) with hh | hh
                  · 
                    exact rcs_b28 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact rcs_b29 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total τ (9/10) with hh | hh
              · 
                exact rcs_b30 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total σ (19/32) with hh | hh
                · 
                  exact rcs_b31 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcs_b32 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total τ (21/25) with hh | hh
          · 
            exact rcs_b33 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total σ (11/16) with hh | hh
            · 
              exact rcs_b34 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcs_b35 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      rcases le_total τ (18/25) with hh | hh
      · 
        exact rcs_b36 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        rcases le_total σ (7/8) with hh | hh
        · 
          exact rcs_b37 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          exact rcs_b38 σ τ (by linarith) (by linarith) (by linarith) (by linarith)


theorem rc_full_shot_1 : ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im → s.im ≤ (24/25) → riemannZeta s ≠ 0 := by
  intro s h1 h2 h3 h4
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  exact zeta_ne_zero_H2 s (by linarith) hs1 (rcs s.re s.im h1.le h2.le h3.le h4)

end EM

end RC
namespace DV
namespace EM
open Complex

noncomputable def emD (a : ℝ) (s : ℂ) : ℂ :=
  (((a:ℝ):ℂ) ^ (1 - s) - (((a + 1 : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) - (((a + 1 : ℝ)) : ℂ) ^ (-s)

theorem emD_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emD a s = s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set F : ℝ → ℂ := fun u => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s) - (u : ℂ) ^ (1 - s) / (1 - s)
  have hF : ∀ x ∈ Set.uIcc a (a+1), HasDerivAt F (-s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have d0 : HasDerivAt (fun u : ℝ => (((u - a : ℝ)) : ℂ)) 1 x := by
      have := ((hasDerivAt_id x).sub_const a).ofReal_comp
      simpa using this
    have := (d0.mul d1).sub (d2.div_const (1 - s))
    convert this using 1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    have e1 : (1 - s - 1) = -s := by ring
    have e2 : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * x := by
      rw [show -s = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]; ring_nf
    rw [e1, e2]
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => -s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  have key : s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) = F a - F (a+1) := by
    linear_combination (-1 : ℂ) * hI
  rw [key]
  simp only [F, emD]
  have : (s - 1) = -(1 - s) := by ring
  rw [this]
  field_simp
  push_cast
  ring_nf

theorem emI_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (u : ℝ) (hu : u ∈ Set.Icc a (a+1)) :
    ‖(((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-(s.re + 1)) := by
  have hup : 0 < u := lt_of_lt_of_le ha hu.1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hu.1])]
  have : (-s - 1).re = -(s.re + 1) := by simp; ring
  rw [this]
  have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
  nlinarith [hu.2]

theorem emD_bound_tele (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => emI_pt a ha s u ⟨hu.1.le, hu.2⟩)) ?_
  · refine hle.trans (le_of_eq ?_)
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
    have : -(s.re + 1) + 1 = -s.re := by ring
    rw [this]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt

theorem emD_bound_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
    (C := a ^ (-(s.re + 1)))
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)) (by
      intro u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      refine (emI_pt a ha s u ⟨hu.1.le, hu.2⟩).trans ?_
      exact Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith))
  refine this.trans (le_of_eq ?_)
  rw [show a + 1 - a = 1 by ring]; simp

open Filter Topology

theorem tele_tsum {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (l : E)
    (hs : Summable (fun n => f n - f (n+1))) (h : Tendsto f atTop (𝓝 l)) :
    ∑' n, (f n - f (n+1)) = f 0 - l := by
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => ∑ i ∈ Finset.range n, (f i - f (i+1))) atTop (𝓝 (f 0 - l)) := by
    simp_rw [Finset.sum_range_sub']; exact tendsto_const_nhds.sub h
  exact tendsto_nhds_unique h1 h2

theorem rpow_tend_zero (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ((N:ℝ) + k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hσ).comp h1

theorem tele_real (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) ∧
    ∑' k : ℕ, (((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) = (N:ℝ) ^ (-σ) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hnn : ∀ k : ℕ, 0 ≤ ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ) := by
    intro k
    have : ((N:ℝ) + (k+1:ℕ)) ^ (-σ) ≤ ((N:ℝ) + k) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    linarith
  have hsum : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    apply summable_of_sum_range_le hnn (c := (N:ℝ) ^ (-σ))
    intro n
    have := Finset.sum_range_sub' (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) n
    rw [this]
    simp only [Nat.cast_zero, add_zero, sub_le_self_iff]
    positivity
  refine ⟨hsum, ?_⟩
  have := tele_tsum (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) 0 hsum (rpow_tend_zero N hN σ hσ)
  simpa using this

noncomputable def emTail (N : ℕ) (s : ℂ) : ℂ := ∑' k : ℕ, emD ((N:ℝ) + k) s

theorem emD_shift_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) (k : ℕ) :
    ‖emD ((N:ℝ) + k) s‖ ≤ ‖s‖ / s.re * (((N:ℝ) + k) ^ (-s.re) - ((N:ℝ) + (k+1:ℕ)) ^ (-s.re)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := emD_bound_tele ((N:ℝ) + k) (by positivity) s hs0 hs
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [show (N:ℝ) + (k + 1) = (N:ℝ) + k + 1 by ring]
  field_simp

theorem emTail_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emD ((N:ℝ) + k) s) :=
  Summable.of_norm_bounded ((tele_real N hN s.re hs0).1.mul_left (‖s‖ / s.re))
    (emD_shift_bound N hN s hs0 hs)

/-- R2: the tail bound. -/
theorem emTail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ ≤ ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum (emD_shift_bound N hN s hs0 hs) (emTail_summable N hN s hs0 hs).norm
    (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

noncomputable def emMain (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) - emTail N s

theorem em_of_one_lt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = emMain N s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hfs : Summable f := by
    have := (Complex.summable_one_div_nat_cpow.2 hs)
    exact (summable_nat_add_iff 1).2 this |>.congr (fun n => by simp [hf])
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsplit := hfs.sum_add_tsum_nat_add N
  set B : ℕ → ℂ := fun k => ((((N:ℝ) + k + 1 : ℝ)) : ℂ) ^ (-s) with hB
  have hBf : ∀ k : ℕ, B k = f (k + N) := by
    intro k
    simp only [hB, hf]
    rw [Complex.cpow_neg]; push_cast; rw [one_div]; ring_nf
  have hBs : Summable B := ((summable_nat_add_iff N).2 hfs).congr (fun k => (hBf k).symm)
  set g : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (1 - s) / (s - 1) with hg
  have hD : ∀ k : ℕ, emD ((N:ℝ) + k) s = (g k - g (k+1)) - B k := by
    intro k
    simp only [emD, hg, hB]
    push_cast
    rw [sub_div]; ring_nf
  have hDs := emTail_summable N hN s hs0 hs1
  have hAs : Summable (fun k => g k - g (k+1)) :=
    (hDs.add hBs).congr (fun k => by rw [hD k]; ring)
  have hgt : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ k : ℕ, ‖g k‖ = ((N:ℝ) + k) ^ (-(s.re - 1)) / ‖s - 1‖ := by
      intro k
      simp only [hg]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      congr 2; simp
    simp_rw [e]
    have := (rpow_tend_zero N hN (s.re - 1) (by linarith)).div_const ‖s - 1‖
    simpa using this
  have hA := tele_tsum g 0 hAs hgt
  have hT : emTail N s = (∑' k, (g k - g (k+1))) - ∑' k, B k := by
    unfold emTail
    rw [← hAs.tsum_sub hBs]
    exact tsum_congr hD
  have hBsum : ∑' k, B k = ∑' k, f (k + N) := tsum_congr hBf
  unfold emMain
  rw [hT, hA, hBsum, hz]
  simp only [hg, sub_zero]
  push_cast
  simp only [add_zero]
  linear_combination (-1 : ℂ) * hsplit
theorem halfplane_ne_one_preconnected : IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  have hA : IsPreconnected {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected)
  have hB : IsPreconnected {z : ℂ | 0 < z.re ∧ z.im < 0} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected)
  have hC : IsPreconnected {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  have hD : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hCA := hC.union (1/2 + Complex.I) (by norm_num) (by norm_num) hA
  have hCAB := hCA.union (1/2 - Complex.I) (Or.inl (by norm_num)) (by norm_num) hB
  have hall := hCAB.union (2 + Complex.I) (by simp only [Set.mem_union, Set.mem_setOf_eq]; norm_num) (by norm_num) hD
  convert hall using 1
  ext z
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_union]
  constructor
  · rintro ⟨h0, h1⟩
    rcases lt_trichotomy z.re 1 with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨h0, h⟩))
    · rcases lt_trichotomy z.im 0 with i | i | i
      · exact Or.inl (Or.inr ⟨h0, i⟩)
      · exact absurd (Complex.ext (by simpa using h) (by simpa using i)) h1
      · exact Or.inl (Or.inl (Or.inr ⟨h0, i⟩))
    · exact Or.inr h
  · rintro (((⟨h0, h⟩ | ⟨h0, h⟩) | ⟨h0, h⟩) | h)
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩

theorem emTail_diff (N : ℕ) (hN : 1 ≤ N) : DifferentiableOn ℂ (emTail N) ({s : ℂ | 0 < s.re} \ {1}) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  intro z hz
  have hz0 : 0 < z.re := hz.1
  have hz1 : z ≠ 1 := hz.2
  set δ := z.re / 2
  set R := ‖z‖ + 1
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < R} \ {1}
  have hU : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)).sdiff isClosed_singleton
  have hzU : z ∈ U := ⟨⟨by simp only [δ]; linarith, by simp only [R]; linarith⟩, hz1⟩
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : Summable (fun k : ℕ => R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
    apply Summable.mul_left
    have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  have hd : DifferentiableOn ℂ (emTail N) U := by
    apply differentiableOn_tsum_of_summable_norm hsum
    · intro k s hs
      have hs1 : s ≠ 1 := hs.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      have hpos1 : (0:ℝ) < (N:ℝ) + k + 1 := by positivity
      unfold emD
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · refine DifferentiableAt.div ?_ (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hs1)
        · apply DifferentiableAt.sub
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos.ne'))
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos1.ne'))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hpos1.ne'))
    · exact hU
    · intro k s hs
      have hsre : δ < s.re := hs.1.1
      have hR : ‖s‖ < R := hs.1.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      refine (emD_bound_pt ((N:ℝ) + k) hpos s (by linarith) hs.2).trans ?_
      have e1 : ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ ((N:ℝ) + k) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
      have e2 : ((N:ℝ) + k) ^ (-(δ + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hp : 0 ≤ ((N:ℝ) + k) ^ (-(s.re + 1)) := by positivity
      calc ‖s‖ * ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ R * ((N:ℝ) + k) ^ (-(s.re + 1)) := by gcongr
        _ ≤ R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
          have : 0 ≤ R := le_trans (norm_nonneg _) hR.le
          gcongr; exact e1.trans e2
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- R1: first-order Euler–Maclaurin on Re s > 0, s ≠ 1. -/
theorem zeta_euler_maclaurin (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
      - ∑' k : ℕ, emD ((N:ℝ) + k) s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hg : AnalyticOnNhd ℂ (emMain N) ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hN0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have dS : DifferentiableAt ℂ (fun s : ℂ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s) z := by
      apply DifferentiableAt.fun_sum
      intro n _
      apply DifferentiableAt.div (differentiableAt_const _)
      · exact differentiableAt_id.const_cpow (Or.inl (by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'))
      · intro h
        rw [Complex.cpow_eq_zero_iff] at h
        have hn : ((n:ℂ) + 1) ≠ 0 := by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'
        exact hn h.1
    have dP : DifferentiableAt ℂ (fun s : ℂ => (N : ℂ) ^ (1 - s) / (s - 1)) z :=
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hN0)).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hz1)
    have dT : DifferentiableAt ℂ (emTail N) z :=
      (emTail_diff N hN z hz).differentiableAt (hU.mem_nhds hz)
    exact ((dS.add dP).sub dT).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ riemannZeta ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hev : Filter.EventuallyEq (nhds (2:ℂ)) riemannZeta (emMain N) := by
    have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto (2 : ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
    filter_upwards [this] with z hz
    exact em_of_one_lt N hN z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg halfplane_ne_one_preconnected
    (show (2:ℂ) ∈ ({s : ℂ | 0 < s.re} \ {1}) from ⟨by simp, by norm_num⟩) hev ⟨h0, h1⟩

/-- R4: the certified-check criterion. -/
theorem zeta_ne_zero_of_main_gt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ * (N:ℝ) ^ (-s.re) / s.re <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hb := emTail_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) = emTail N s := by
    unfold emTail; linear_combination -e
  rw [this] at h
  linarith

theorem emD_bound_strict (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ < ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at hs0)
  rw [emD_integral a ha s hs, norm_mul]
  apply mul_lt_mul_of_pos_left _ hsn
  have hc1 : ContinuousOn (fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact ((continuousAt_id.sub continuousAt_const).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt
  have hc2 : ContinuousOn (fun u : ℝ => u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]))
    (hc1.intervalIntegrable_of_Icc (by linarith))
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show a < a + 1 by linarith) hc1 hc2
    (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
      nlinarith [hu.2])
    ⟨a, ⟨le_rfl, by linarith⟩, by simp; positivity⟩
  refine lt_of_le_of_lt hle (lt_of_lt_of_le hlt (le_of_eq ?_))
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have : -(s.re + 1) + 1 = -s.re := by ring
  rw [this]
  field_simp
  ring

theorem emTail_bound_strict (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ < ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold emTail
  refine lt_of_le_of_lt (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm) ?_
  have h0 : ‖emD ((N:ℝ) + (0:ℕ)) s‖ <
      ‖s‖ / s.re * (((N:ℝ) + (0:ℕ)) ^ (-s.re) - ((N:ℝ) + (0+1:ℕ)) ^ (-s.re)) := by
    have := emD_bound_strict ((N:ℝ) + (0:ℕ)) (by simp; linarith) s hs0 hs
    refine this.trans_le (le_of_eq ?_)
    push_cast; ring_nf
  refine lt_of_lt_of_le (Summable.tsum_lt_tsum (i := 0) (emD_shift_bound N hN s hs0 hs) h0
    (emTail_summable N hN s hs0 hs).norm (ht.1.mul_left _)) (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

/-- R3 (general form): ζ(s) ≠ 0 when 0 < Re s, s ≠ 1 and ‖s - 1‖ ≤ Re s. -/
theorem zeta_ne_zero_of_norm_sub_one_le (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ ≤ s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_bound_strict 1 le_rfl s h0 h1
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1]
    field_simp
    ring
  rw [hT, norm_div] at hb
  simp at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_lt_div_iff₀ hn1 h0] at hb
  nlinarith

/-- R3 (THE CARVE): a parabola-shaped zero-free region inside Q. -/
theorem zeta_ne_zero_parabola (s : ℂ) (h1 : 1 / 2 < s.re) (h2 : s.re < 1)
    (h3 : s.im ^ 2 ≤ 2 * s.re - 1) : riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_norm_sub_one_le s (by linarith) hs1
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hn := norm_nonneg (s - 1)
  nlinarith

end EM

open Complex

theorem zeta_growth_raw (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re := by
  have h := EM.zeta_euler_maclaurin 1 le_rfl s h0 h1
  have ht := EM.emTail_bound 1 le_rfl s h0 h1
  have he : EM.emTail 1 s = ∑' k : ℕ, EM.emD (((1:ℕ):ℝ) + k) s := rfl
  rw [h, ← he]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, Nat.cast_zero, zero_add,
    one_cpow, div_one] at ht ⊢
  simp only [Real.one_rpow, mul_one] at ht
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  calc ‖1 + 1 / (s - 1) - EM.emTail 1 s‖ ≤ ‖(1:ℂ)‖ + ‖1 / (s - 1)‖ + ‖EM.emTail 1 s‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re := by
        rw [norm_one, norm_div, norm_one]; linarith

theorem zeta_two_line_lower (γ : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta (2 + (γ:ℂ) * I)‖ := by
  set s : ℂ := 2 + (γ:ℂ) * I with hsdef
  have hre : s.re = 2 := by simp [hsdef]
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := s) (by rw [hre]; norm_num)
  have hnorm : ∀ n : ℕ, ‖1 / ((n:ℂ) + 1 + 1) ^ s‖ = 1 / ((n:ℝ) + 2) ^ (2:ℝ) := by
    intro n
    have : ((n:ℂ) + 1 + 1) = (((n:ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre]
  have hS : HasSum (fun n : ℕ => 1 / ((n:ℝ) + 2) ^ (2:ℝ)) (Real.pi ^ 2 / 6 - 1) := by
    have h2 := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 2] at h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one] at h2
    norm_num at h2
    convert h2 using 1
    funext n; rw [Real.rpow_two, one_div]
  have hsum : Summable (fun n : ℕ => 1 / ((n:ℂ) + 1 + 1) ^ s) := by
    refine Summable.of_norm ?_
    simp_rw [hnorm]; exact hS.summable
  have hsplit := hsum.tsum_eq_zero_add
  have hsum0 : Summable (fun n : ℕ => 1 / ((n:ℂ) + 1) ^ s) := by
    exact (summable_nat_add_iff 1).mp (by simpa using hsum)
  rw [hz, hsum0.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, Nat.cast_add, Nat.cast_one]
  have hb : ‖∑' n : ℕ, 1 / ((n:ℂ) + 1 + 1) ^ s‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    refine (norm_tsum_le_tsum_norm (by simp_rw [hnorm]; exact hS.summable)).trans (le_of_eq ?_)
    simp_rw [hnorm]; exact hS.tsum_eq
  have := norm_sub_norm_le (1:ℂ) (-(∑' n : ℕ, 1 / ((n:ℂ) + 1 + 1) ^ s))
  rw [norm_one, norm_neg, sub_neg_eq_add] at this
  linarith

noncomputable def gz : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

lemma gz_of_ne {z : ℂ} (h : z ≠ 1) : gz z = (z - 1) * riemannZeta z := by
  simp [gz, Function.update_of_ne h]

lemma gz_one : gz 1 = 1 := by simp [gz]

lemma gz_eventually {z : ℂ} (h : z ≠ 1) :
    gz =ᶠ[nhds z] (fun s => (s - 1) * riemannZeta s) := by
  filter_upwards [isOpen_compl_singleton.mem_nhds h] with w hw
  exact gz_of_ne hw

lemma gz_diffAt_ne {z : ℂ} (h : z ≠ 1) : DifferentiableAt ℂ gz z := by
  refine ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta h)).congr_of_eventuallyEq
    (gz_eventually h)

lemma gz_differentiable : Differentiable ℂ gz := by
  intro z
  by_cases h : z = 1
  · subst h
    have hc : ContinuousAt gz 1 := by
      unfold gz
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc).differentiableAt
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact gz_diffAt_ne hw
  · exact gz_diffAt_ne h

lemma gz_logderiv {z : ℂ} (h : z ≠ 1) (hz : riemannZeta z ≠ 0) :
    -deriv gz z / gz z = -deriv riemannZeta z / riemannZeta z - 1 / (z - 1) := by
  rw [(gz_eventually h).deriv_eq, gz_of_ne h]
  have hd : deriv (fun s => (s - 1) * riemannZeta s) z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    have h0 : HasDerivAt (fun s : ℂ => s - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have := h0.mul (differentiableAt_riemannZeta h).hasDerivAt
    have h2 : HasDerivAt (fun s => (s - 1) * riemannZeta s)
        (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z := this
    rw [h2.deriv]; ring
  rw [hd]
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

lemma gz_zero {w : ℂ} (h : gz w = 0) : w ≠ 1 ∧ riemannZeta w = 0 := by
  have hw : w ≠ 1 := by rintro rfl; simp [gz_one] at h
  refine ⟨hw, ?_⟩
  rw [gz_of_ne hw] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd (sub_eq_zero.mp h') hw
  · exact h'

noncomputable def zH (s : ℂ) : ℂ :=
  ((s - 1) * (completedRiemannZeta₀ s - 1 / s) + 1) / Complex.Gammaℝ s

lemma gammaR_diffAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gammaℝ s := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) s := by
    refine DifferentiableAt.comp (g := Complex.Gamma) (f := fun s : ℂ => s / 2) s ?_ (by fun_prop)
    refine Complex.differentiableAt_Gamma _ (fun m hm => ?_)
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have e : Complex.Gammaℝ = fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) :=
    funext Complex.Gammaℝ_def
  rw [e]; exact h1.mul h2

lemma zH_diffOn : DifferentiableOn ℂ zH {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs'
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold zH
  refine DifferentiableAt.div ?_ (gammaR_diffAt hs') (Complex.Gammaℝ_ne_zero_of_re_pos hs')
  have := differentiable_completedZeta₀ s
  fun_prop (disch := exact hs0)

lemma zeta_eq_zH {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) : riemannZeta s = zH s / (s - 1) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hs1' : 1 - s ≠ 0 := by intro h; apply hs1; linear_combination -h
  rw [riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq, zH]
  field_simp
  ring

lemma zH_one : zH 1 = 1 := by simp [zH, Complex.Gammaℝ_one]

lemma zH_ne_zero_real {σ : ℝ} (h1 : 1 ≤ σ) : zH (σ:ℂ) ≠ 0 := by
  rcases h1.eq_or_lt with h | h
  · subst h; simp [zH_one]
  · intro hz
    have hre : 0 < ((σ:ℂ)).re := by simp; linarith
    have hne : (σ:ℂ) ≠ 1 := by
      intro e; have := congrArg Complex.re e; simp at this; linarith
    have := zeta_eq_zH hre hne
    rw [hz, zero_div] at this
    exact riemannZeta_ne_zero_of_one_le_re (s := (σ:ℂ)) (by simp; linarith) this

lemma zH_deriv_cont : ContinuousOn (deriv zH) {s : ℂ | 0 < s.re} := by
  have hop : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((zH_diffOn.analyticOnNhd hop).deriv).continuousOn

lemma neg_logderiv_eq {σ : ℝ} (h1 : 1 < σ) :
    -deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)
      = 1 / ((σ:ℂ) - 1) - deriv zH (σ:ℂ) / zH (σ:ℂ) := by
  have hre : 0 < ((σ:ℂ)).re := by simp; linarith
  have hne : (σ:ℂ) - 1 ≠ 0 := by
    intro e; have := congrArg Complex.re e; simp at this; linarith
  have hzH : zH (σ:ℂ) ≠ 0 := zH_ne_zero_real h1.le
  have hU : {s : ℂ | 0 < s.re ∧ s ≠ 1} ∈ nhds (σ:ℂ) := by
    have o1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have o2 : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    exact (o1.inter o2).mem_nhds ⟨hre, by intro e; have := congrArg Complex.re e; simp at this; linarith⟩
  have hev : riemannZeta =ᶠ[nhds (σ:ℂ)] fun s => zH s / (s - 1) := by
    filter_upwards [hU] with s hs using zeta_eq_zH hs.1 hs.2
  have hd : DifferentiableAt ℂ zH (σ:ℂ) := zH_diffOn.differentiableAt (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hre)
  have hder : HasDerivAt (fun s => zH s / (s - 1))
      ((deriv zH (σ:ℂ) * ((σ:ℂ) - 1) - zH (σ:ℂ) * 1) / ((σ:ℂ) - 1) ^ 2) (σ:ℂ) :=
    hd.hasDerivAt.div ((hasDerivAt_id _).sub_const 1) hne
  rw [hev.deriv_eq, hder.deriv, hev.eq_of_nhds]
  field_simp
  ring

theorem zetaHyp1_proof : ∃ C1 : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + C1 := by
  have hK : IsCompact (Complex.ofReal '' Set.Icc (1:ℝ) 2) := isCompact_Icc.image Complex.continuous_ofReal
  have hsub : Complex.ofReal '' Set.Icc (1:ℝ) 2 ⊆ {s : ℂ | 0 < s.re} := by
    rintro _ ⟨x, hx, rfl⟩; simp; linarith [hx.1]
  have hc : ContinuousOn (fun s => deriv zH s / zH s) (Complex.ofReal '' Set.Icc (1:ℝ) 2) := by
    refine ContinuousOn.div (zH_deriv_cont.mono hsub) ((zH_diffOn.continuousOn).mono hsub) ?_
    rintro _ ⟨x, hx, rfl⟩; exact zH_ne_zero_real hx.1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨M, fun σ h1 h2 => ?_⟩
  rw [neg_logderiv_eq h1]
  have hb := hM (σ:ℂ) ⟨σ, ⟨h1.le, h2⟩, rfl⟩
  have hre : (deriv zH (σ:ℂ) / zH (σ:ℂ)).re ≥ -M := by
    have := Complex.abs_re_le_norm (deriv zH (σ:ℂ) / zH (σ:ℂ))
    have := neg_abs_le (deriv zH (σ:ℂ) / zH (σ:ℂ)).re
    linarith
  have hr : (1 / ((σ:ℂ) - 1)).re = 1 / (σ - 1) := by
    have : (1 / ((σ:ℂ) - 1)) = ((1 / (σ - 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [Complex.sub_re, hr]; linarith


open Real

theorem L1_trig' (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (1 + Real.cos θ)]

lemma lam_term_re (σ t : ℝ) (n : ℕ) :
    (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ:ℂ) + t * Complex.I) n).re
      = ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n:ℝ) ≠ 0 := by positivity
    have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_def_of_ne_zero hnc, div_eq_mul_inv,
      ← Complex.exp_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
    rw [Complex.re_ofReal_mul, Complex.exp_re, Real.rpow_def_of_pos (by positivity)]
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [Real.cos_neg]
    ring_nf


lemma neg_logderiv_re (σ t : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n)) ∧
    (-deriv riemannZeta ((σ:ℂ) + t * Complex.I) / riemannZeta ((σ:ℂ) + t * Complex.I)).re
      = ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  have hre : 1 < ((σ:ℂ) + t * Complex.I).re := by simpa using hσ
  have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt hre
  have hsum : Summable (fun n : ℕ => (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ:ℂ) + t * Complex.I) n).re) :=
    hs.mapL Complex.reCLM
  simp_rw [lam_term_re] at hsum
  refine ⟨hsum, ?_⟩
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, LSeries,
    Complex.re_tsum hs]
  exact tsum_congr (fun n => lam_term_re σ t n)

theorem logderiv_341 {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re
      + 4 * (-deriv riemannZeta ((σ:ℂ) + t * Complex.I) / riemannZeta ((σ:ℂ) + t * Complex.I)).re
      + (-deriv riemannZeta ((σ:ℂ) + (2*t:ℝ) * Complex.I) / riemannZeta ((σ:ℂ) + (2*t:ℝ) * Complex.I)).re := by
  have h0 := neg_logderiv_re σ 0 hσ
  have h1 := neg_logderiv_re σ t hσ
  have h2 := neg_logderiv_re σ (2*t) hσ
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_mul, Real.cos_zero, mul_one] at h0
  rw [h0.2, h1.2, h2.2, ← tsum_mul_left, ← tsum_mul_left,
    ← (h0.1.mul_left 3).tsum_add (h1.1.mul_left 4),
    ← ((h0.1.mul_left 3).add (h1.1.mul_left 4)).tsum_add h2.1]
  refine tsum_nonneg (fun n => ?_)
  have hc := L1_trig' (t * Real.log n)
  have hp : 0 ≤ ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have : 3 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ))
      + 4 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n))
      + ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)
      = (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ)) * (3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * (t * Real.log n))) := by
    rw [show 2 * t * Real.log n = 2 * (t * Real.log n) by ring]; ring
  show 0 ≤ 3 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ))
      + 4 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n))
      + ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)
  rw [this]; exact mul_nonneg hp hc


def ZetaHyp1 : Prop := ∃ C1 : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
  (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + C1

def ZetaHyp3 : Prop := ∃ C : ℝ, ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 2 → β < σ →
  riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
  (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
    ≤ C * Real.log |γ| - 1 / (σ - β)

def ZetaHyp3b : Prop := ∃ C : ℝ, ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
  (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
    ≤ C * Real.log |γ|

theorem zeta_zero_free_of_hyp (H1 : ZetaHyp1) (H3 : ZetaHyp3) (H3b : ZetaHyp3b) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  obtain ⟨C1, h1⟩ := H1
  obtain ⟨C3, h3⟩ := H3
  obtain ⟨C4, h4⟩ := H3b
  set K : ℝ := 6 * |C1| + 4 * |C3| + 2 * |C4| + 1 with hK
  have hK1 : 1 ≤ K := by
    have := abs_nonneg C1; have := abs_nonneg C3; have := abs_nonneg C4; linarith
  have hKpos : 0 < K := by linarith
  refine ⟨1 / (14 * K), by positivity, ?_⟩
  intro β t ht hβ hz
  have hlog2 : (1:ℝ)/2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL2 : Real.log 2 ≤ Real.log |t| := Real.log_le_log (by norm_num) ht
  set L := Real.log |t| with hL
  have hLpos : 0 < L := by linarith
  by_cases hb1 : 1 ≤ β
  · exact riemannZeta_ne_zero_of_one_le_re (s := (β:ℂ) + (t:ℂ) * Complex.I) (by simpa using hb1) hz
  push Not at hb1
  set a : ℝ := 1 / (2 * K * L) with ha
  have hapos : 0 < a := by positivity
  have hKL : 0 < K * L := by positivity
  have hσ1 : 1 < 1 + a := by linarith
  have hale : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]; nlinarith
  set σ : ℝ := 1 + a with hσ
  have hσ2 : σ ≤ 2 := by linarith
  have hβσ : β < σ := by linarith
  have e3 := logderiv_341 (σ := σ) (by linarith) t
  have hA := h1 σ (by linarith) hσ2
  have hB := h3 t ht σ β (by linarith) hσ2 hβσ hz
  have ht2 : 2 ≤ |2 * t| := by rw [abs_mul]; norm_num; linarith
  have hD := h4 (2*t) ht2 σ (by linarith) hσ2
  have hlog2t : Real.log |2 * t| ≤ 2 * L := by
    rw [abs_mul, Real.log_mul (by norm_num) (by positivity)]
    have : |(2:ℝ)| = 2 := by norm_num
    rw [this]; linarith
  have hsub : σ - 1 = a := by rw [hσ]; ring
  have hinv : 1 / (σ - 1) = 2 * K * L := by rw [hsub, ha]; field_simp
  rw [hinv] at hA
  have hd : 0 < σ - β := by linarith
  have hC1 : C1 ≤ 2 * |C1| * L := by
    have := le_abs_self C1; have := abs_nonneg C1; nlinarith
  have hC3 : C3 * L ≤ |C3| * L := mul_le_mul_of_nonneg_right (le_abs_self C3) hLpos.le
  have hC4 : C4 * Real.log |2 * t| ≤ |C4| * (2 * L) := by
    calc C4 * Real.log |2 * t| ≤ |C4| * Real.log |2 * t| :=
          mul_le_mul_of_nonneg_right (le_abs_self C4) (by linarith [Real.log_nonneg (show (1:ℝ) ≤ |2*t| by linarith)])
      _ ≤ |C4| * (2 * L) := mul_le_mul_of_nonneg_left hlog2t (abs_nonneg _)
  have hKe : K * L = 6 * |C1| * L + 4 * |C3| * L + 2 * |C4| * L + L := by rw [hK]; ring
  have hq : 4 * (1 / (σ - β)) ≤ 7 * K * L := by nlinarith
  have hqd : 4 ≤ 7 * K * L * (σ - β) := by
    have h1' : (1 / (σ - β)) * (σ - β) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hq hd.le]
  have hx : 1 / (14 * K) / L = 1 / (14 * K * L) := by field_simp
  rw [hx] at hβ
  have hlt : σ - β < 4 / (7 * K * L) := by
    have : 4 / (7 * K * L) = 1 / (2 * K * L) + 1 / (14 * K * L) := by field_simp; norm_num
    rw [this]; linarith
  rw [lt_div_iff₀ (by positivity)] at hlt
  nlinarith


theorem zeta_zero_free_region_of_hyp3 (H3 : ZetaHyp3) (H3b : ZetaHyp3b) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_of_hyp zetaHyp1_proof H3 H3b

namespace QL

open ZetaAsymptotics

/-- ζ(σ) is the real series Σ 1/(n+1)^σ for real σ > 1. -/
theorem zeta_ofReal_eq_tsum {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta (σ : ℂ) = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hσ)]
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ σ) :=
    Real.summable_one_div_nat_rpow.mpr hσ
  have h1 : (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ) = ∑' n : ℕ, 1 / (n : ℝ) ^ σ := by
    rw [hs.tsum_eq_zero_add]
    simp [Real.zero_rpow (by linarith : σ ≠ 0)]
  rw [h1, Complex.ofReal_tsum]
  congr 1
  funext n
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  simp

theorem zeta_real_im_zero {σ : ℝ} (hσ : 1 < σ) : (riemannZeta (σ : ℂ)).im = 0 := by
  rw [zeta_ofReal_eq_tsum hσ, Complex.ofReal_im]

lemma term_le_tele {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    term n σ ≤ ((n : ℝ) ^ (-σ) - ((n : ℝ) + 1) ^ (-σ)) / σ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ∉ Set.uIcc (n : ℝ) (n + 1) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h; linarith [h.1]
  have hI : ∫ x in (n : ℝ)..(n + 1), x ^ (-σ - 1)
      = ((n : ℝ) ^ (-σ) - ((n : ℝ) + 1) ^ (-σ)) / σ := by
    rw [integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
    have : -σ - 1 + 1 = -σ := by ring
    rw [this]
    field_simp
    ring
  rw [← hI]
  unfold term
  apply intervalIntegral.integral_mono_on (by linarith) (term_welldef hn hσ)
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.rpow_const continuousOn_id
    intro x hx; left
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp only [id]; linarith [hx.1]
  · intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hpos : 0 < x ^ (σ + 1) := Real.rpow_pos_of_pos hx0 _
    rw [show -σ - 1 = -(σ + 1) by ring, Real.rpow_neg hx0.le, div_le_iff₀ hpos,
      inv_mul_cancel₀ hpos.ne']
    linarith [hx.2]

lemma termTSum_le {σ : ℝ} (hσ : 1 < σ) : termTSum σ ≤ 1 / σ := by
  have hσ0 : 0 < σ := by linarith
  unfold termTSum
  apply Real.tsum_le_of_sum_range_le (fun n => term_nonneg _ _)
  intro N
  calc ∑ i ∈ Finset.range N, term (i + 1) σ
      ≤ ∑ i ∈ Finset.range N,
          (((i + 1 : ℕ) : ℝ) ^ (-σ) - (((i + 1 : ℕ) : ℝ) + 1) ^ (-σ)) / σ :=
        Finset.sum_le_sum (fun i _ => term_le_tele (Nat.succ_pos i) hσ0)
    _ = (((0 + 1 : ℕ) : ℝ) ^ (-σ) - (((N + 1 : ℕ) : ℝ)) ^ (-σ)) / σ := by
        rw [← Finset.sum_div]
        congr 1
        have := Finset.sum_range_sub' (fun i : ℕ => (((i + 1 : ℕ) : ℝ)) ^ (-σ)) N
        rw [← this]
        apply Finset.sum_congr rfl
        intro i _
        push_cast; ring_nf
    _ ≤ 1 / σ := by
        apply div_le_div_of_nonneg_right _ hσ0.le
        have : 0 ≤ (((N + 1 : ℕ) : ℝ)) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        simp only [zero_add, Nat.cast_one, Real.one_rpow]
        linarith

theorem zeta_real_bounds {σ : ℝ} (hσ : 1 < σ) :
    1 / (σ - 1) ≤ (riemannZeta (σ : ℂ)).re ∧ (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  rw [zeta_ofReal_eq_tsum hσ, Complex.ofReal_re]
  have hA := zeta_limit_aux1 hσ
  have hT0 : 0 ≤ termTSum σ := tsum_nonneg (fun n => term_nonneg _ _)
  have hT1 := termTSum_le hσ
  have hT1' : σ * termTSum σ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hT1 hσ0.le
    rwa [mul_one_div_cancel hσ0.ne'] at this
  have hsplit : σ / (σ - 1) = 1 / (σ - 1) + 1 := by field_simp; ring
  constructor
  · nlinarith
  · rw [hsplit]; nlinarith


theorem zeta_345_ge_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖riemannZeta (1 + (x:ℂ))‖ ^ 3 * ‖riemannZeta (1 + (x:ℂ) + Complex.I * y)‖ ^ 4 *
        ‖riemannZeta (1 + (x:ℂ) + 2 * Complex.I * y)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one (1 : DirichletCharacter ℂ 1) hx y
  have e1 : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta := by
    funext s
    simp [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  have e2 : ((1 : DirichletCharacter ℂ 1) ^ 2) = 1 := by simp
  rw [e2, e1, DirichletCharacter.LFunction_modOne_eq] at h
  simpa [norm_mul, norm_pow, mul_assoc] using h

theorem zeta_345_sigma {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖riemannZeta (σ:ℂ)‖ ^ 3 * ‖riemannZeta ((σ:ℂ) + Complex.I * t)‖ ^ 4 *
        ‖riemannZeta ((σ:ℂ) + 2 * Complex.I * t)‖ := by
  have h := zeta_345_ge_one (x := σ - 1) (by linarith) t
  have e : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) = (σ:ℂ) := by push_cast; ring
  rwa [e] at h


theorem zeta_quant_lower {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ((σ - 1) / σ) ^ 3 ≤ ‖riemannZeta ((σ:ℂ) + Complex.I * t)‖ ^ 4 *
      ‖riemannZeta ((σ:ℂ) + 2 * Complex.I * t)‖ := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  obtain ⟨hl, hu⟩ := zeta_real_bounds hσ
  have him := zeta_real_im_zero hσ
  have hpos : 0 < (riemannZeta (σ:ℂ)).re := lt_of_lt_of_le (by positivity) hl
  have hn : ‖riemannZeta (σ:ℂ)‖ = (riemannZeta (σ:ℂ)).re := by
    have : riemannZeta (σ:ℂ) = ((riemannZeta (σ:ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    simp
  have h := zeta_345_sigma hσ t
  rw [hn] at h
  set M := σ / (σ - 1) with hM
  set X := ‖riemannZeta ((σ:ℂ) + Complex.I * t)‖ ^ 4 * ‖riemannZeta ((σ:ℂ) + 2 * Complex.I * t)‖ with hX
  have hX0 : 0 ≤ X := by positivity
  have h3 : (riemannZeta (σ:ℂ)).re ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hpos.le hu 3
  have h1 : 1 ≤ M ^ 3 * X := by
    calc (1:ℝ) ≤ (riemannZeta (σ:ℂ)).re ^ 3 * ‖riemannZeta ((σ:ℂ) + Complex.I * t)‖ ^ 4 *
        ‖riemannZeta ((σ:ℂ) + 2 * Complex.I * t)‖ := h
      _ = (riemannZeta (σ:ℂ)).re ^ 3 * X := by rw [hX]; ring
      _ ≤ M ^ 3 * X := mul_le_mul_of_nonneg_right h3 hX0
  have hk : ((σ - 1) / σ) ^ 3 * M ^ 3 = 1 := by
    rw [hM]; field_simp
  have hp : 0 ≤ ((σ - 1) / σ) ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hp]

end QL
open Complex

/-- Zero-free Landau lemma (center 0): a nonvanishing analytic f on a disk with
  ‖f‖ ≤ e^M ‖f 0‖ has ‖f'/f‖ ≤ 8 (M+1) R/(R-r)^2 on the smaller disk. -/
theorem landau_zero_free_0 {f : ℂ → ℂ} {R r M : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hne : ∀ w ∈ Metric.ball (0:ℂ) R, f w ≠ 0)
    (hM : 0 ≤ M) (hb : ∀ w ∈ Metric.ball (0:ℂ) R, ‖f w‖ ≤ Real.exp M * ‖f 0‖)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖deriv f z / f z‖ ≤ 8 * (M + 1) * R / (R - r) ^ 2 := by
  set D := Metric.ball (0:ℂ) R with hD
  have hR : 0 < R := by linarith
  have h0D : (0:ℂ) ∈ D := Metric.mem_ball_self hR
  have hDo : IsOpen D := Metric.isOpen_ball
  have hd : DifferentiableOn ℂ (fun w => deriv f w / f w) D :=
    (hf.deriv hDo).div hf hne
  obtain ⟨g, hg⟩ := hd.isExactOn_ball
  set L : ℂ → ℂ := fun w => g w - g 0 with hL
  have hLd : ∀ w ∈ D, HasDerivAt L (deriv f w / f w) w := fun w hw => (hg w hw).sub_const _
  have hLdiff : DifferentiableOn ℂ L D := fun w hw => (hLd w hw).differentiableAt.differentiableWithinAt
  have hL0 : L 0 = 0 := by simp [hL]
  -- f = f 0 * exp L
  have hQ : ∀ w ∈ D, f w * Complex.exp (-L w) = f 0 * Complex.exp (-L 0) := by
    intro w hw
    have hfd : ∀ u ∈ D, HasDerivAt f (deriv f u) u := fun u hu =>
      (hf.differentiableAt (hDo.mem_nhds hu)).hasDerivAt
    have hQd : ∀ u ∈ D, HasDerivAt (fun u => f u * Complex.exp (-L u)) 0 u := by
      intro u hu
      have h1 := (hfd u hu).mul ((hLd u hu).neg.cexp)
      convert h1 using 1
      field_simp [hne u hu]
      ring
    refine hDo.is_const_of_deriv_eq_zero (convex_ball 0 R).isPreconnected
      (fun u hu => (hQd u hu).differentiableAt.differentiableWithinAt) (fun u hu => ?_) hw h0D
    exact (hQd u hu).deriv
  have hfe : ∀ w ∈ D, f w = f 0 * Complex.exp (L w) := by
    intro w hw
    have := hQ w hw
    rw [hL0, neg_zero, Complex.exp_zero, mul_one] at this
    rw [← this, mul_assoc, ← Complex.exp_add]; simp
  have hf0 : 0 < ‖f 0‖ := norm_pos_iff.mpr (hne 0 h0D)
  have hre : ∀ w ∈ D, (L w).re ≤ M + 1 := by
    intro w hw
    have h1 := hb w hw
    rw [hfe w hw, norm_mul, Complex.norm_exp, mul_comm] at h1
    have h2 : Real.exp (L w).re ≤ Real.exp M := le_of_mul_le_mul_right h1 hf0
    rw [Real.exp_le_exp] at h2; linarith
  have hBC : ∀ u ∈ D, ‖L u‖ ≤ 2 * (M + 1) * ‖u‖ / (R - ‖u‖) := by
    intro u hu
    have := borelCaratheodory (by linarith : 0 < M + 1) hLdiff hre hR hu
    rw [hL0, norm_zero, zero_mul, zero_div, add_zero] at this
    exact this
  set ρ := (R - r) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hzD : z ∈ D := by rw [hD, Metric.mem_ball, dist_zero_right]; linarith
  have hsub : Metric.closedBall z ρ ⊆ D := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    rw [hD, Metric.mem_ball, dist_zero_right]
    have := norm_le_insert' u z
    have : ‖u‖ ≤ ‖z‖ + ‖u - z‖ := by
      have := norm_add_le z (u - z); simpa using this
    rw [hρ] at hu; linarith
  have hdc : DiffContOnCl ℂ L (Metric.ball z ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hρ0.ne']
    exact hLdiff.mono hsub
  have hsph : ∀ u ∈ Metric.sphere z ρ, ‖L u‖ ≤ 4 * (M + 1) * R / (R - r) := by
    intro u hu
    have huD := hsub (Metric.sphere_subset_closedBall hu)
    rw [Metric.mem_sphere, dist_eq_norm] at hu
    have hun : ‖u‖ ≤ (R + r) / 2 := by
      have : ‖u‖ ≤ ‖z‖ + ‖u - z‖ := by
        have := norm_add_le z (u - z); simpa using this
      rw [hρ] at hu; linarith
    refine (hBC u huD).trans ?_
    have hden : (R - r) / 2 ≤ R - ‖u‖ := by linarith
    have hpos : 0 < (R - r) / 2 := by linarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hu0 : 0 ≤ ‖u‖ := norm_nonneg _
    have hM1 : 0 ≤ M + 1 := by linarith
    have hu1 : ‖u‖ ≤ R := by linarith
    have : 2 * (M + 1) * ‖u‖ * (R - r) ≤ 2 * (M + 1) * R * (R - r) := by
      have : 0 ≤ R - r := by linarith
      gcongr
    have : 2 * (M + 1) * R * (R - r) ≤ 4 * (M + 1) * R * (R - ‖u‖) := by
      have : 0 ≤ (M + 1) * R := by positivity
      nlinarith
    linarith
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 hdc hsph
  rw [(hLd z hzD).deriv] at hC
  refine hC.trans (le_of_eq ?_)
  rw [hρ]; field_simp; ring


noncomputable def zprod (zs : List ℂ) (w : ℂ) : ℂ := (zs.map (fun ρ => w - ρ)).prod

lemma zprod_cons (a : ℂ) (zs : List ℂ) (w : ℂ) : zprod (a :: zs) w = (w - a) * zprod zs w := by
  simp [zprod]

lemma zprod_ne (zs : List ℂ) (z : ℂ) (hne : ∀ ρ ∈ zs, z ≠ ρ) : zprod zs z ≠ 0 := by
  induction zs with
  | nil => simp [zprod]
  | cons a zs ih =>
    rw [zprod_cons]
    exact mul_ne_zero (sub_ne_zero.mpr (hne a (by simp))) (ih (fun ρ hρ => hne ρ (by simp [hρ])))

lemma zprod_norm_le (zs : List ℂ) (s0 w : ℂ) (c : ℝ) (h1 : ∀ ρ ∈ zs, ‖s0 - ρ‖ ≤ c)
    (h2 : ∀ ρ ∈ zs, c ≤ ‖w - ρ‖) : ‖zprod zs s0‖ ≤ ‖zprod zs w‖ := by
  induction zs with
  | nil => simp [zprod]
  | cons a zs ih =>
    rw [zprod_cons, zprod_cons, norm_mul, norm_mul]
    exact mul_le_mul ((h1 a (by simp)).trans (h2 a (by simp)))
      (ih (fun ρ hρ => h1 ρ (by simp [hρ])) (fun ρ hρ => h2 ρ (by simp [hρ])))
      (norm_nonneg _) (norm_nonneg _)

lemma zprod_hasDeriv (zs : List ℂ) (h : ℂ → ℂ) (z : ℂ) (hd : HasDerivAt h (deriv h z) z)
    (hne : ∀ ρ ∈ zs, z ≠ ρ) (hz : h z ≠ 0) :
    HasDerivAt (fun w => zprod zs w * h w)
      (zprod zs z * h z * ((zs.map (fun ρ => 1 / (z - ρ))).sum + deriv h z / h z)) z := by
  induction zs with
  | nil =>
    convert hd using 1
    · funext w; simp [zprod]
    · simp [zprod]; field_simp
  | cons a zs ih =>
    have ha : z - a ≠ 0 := sub_ne_zero.mpr (hne a (by simp))
    have ih' := ih (fun ρ hρ => hne ρ (by simp [hρ]))
    have h1 := ((hasDerivAt_id z).sub_const a).mul ih'
    convert h1 using 1
    · funext w; simp [zprod_cons]; ring
    · simp only [zprod_cons, List.map_cons, List.sum_cons, id]
      field_simp
      ring

/-- Landau lemma for a factored function f = (∏ (w - ρ)) h, h zero-free on the inner disk. -/
theorem landau_factored {f h : ℂ → ℂ} {s0 : ℂ} {r1 r2 R M : ℝ} (hr1 : 0 ≤ r1) (h12 : r1 < r2)
    (h2R : 2 * r2 ≤ R) (zs : List ℂ) (hzs : ∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r2)
    (hh : DifferentiableOn ℂ h (Metric.closedBall s0 R))
    (hhne : ∀ w ∈ Metric.closedBall s0 r2, h w ≠ 0)
    (hfac : ∀ w ∈ Metric.closedBall s0 R, f w = zprod zs w * h w)
    (hf0 : f s0 ≠ 0) (hM : 0 ≤ M)
    (hb : ∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖)
    {z : ℂ} (hz : ‖z - s0‖ ≤ r1) (hzne : ∀ ρ ∈ zs, z ≠ ρ) :
    ‖deriv f z / f z - (zs.map (fun ρ => 1 / (z - ρ))).sum‖ ≤ 8 * (M + 1) * r2 / (r2 - r1) ^ 2 := by
  have hr2 : 0 < r2 := by linarith
  have hR : 0 < R := by linarith
  have hs0R : s0 ∈ Metric.closedBall s0 R := Metric.mem_closedBall_self hR.le
  have hs0r2 : s0 ∈ Metric.closedBall s0 r2 := Metric.mem_closedBall_self hr2.le
  have hP0 : zprod zs s0 ≠ 0 := by
    intro h0; apply hf0; rw [hfac s0 hs0R, h0, zero_mul]
  have hhs0 : h s0 ≠ 0 := hhne s0 hs0r2
  have hhd : ∀ w ∈ Metric.ball s0 R, DifferentiableAt ℂ h w := fun w hw =>
    hh.differentiableAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) Metric.ball_subset_closedBall)
  -- maximum modulus for h
  have hmax : ∀ w ∈ Metric.closedBall s0 R, ‖h w‖ ≤ Real.exp M * ‖h s0‖ := by
    intro w hw
    have hdc : DiffContOnCl ℂ h (Metric.ball s0 R) := by
      apply DifferentiableOn.diffContOnCl; rw [closure_ball s0 hR.ne']; exact hh
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc ?_
      (by rw [closure_ball s0 hR.ne']; exact hw)
    intro u hu
    rw [frontier_ball s0 hR.ne'] at hu
    have huR : u ∈ Metric.closedBall s0 R := Metric.sphere_subset_closedBall hu
    rw [Metric.mem_sphere, dist_eq_norm] at hu
    have hPle : ‖zprod zs s0‖ ≤ ‖zprod zs u‖ := by
      refine zprod_norm_le zs s0 u r2 (fun ρ hρ => by rw [norm_sub_rev]; exact hzs ρ hρ) (fun ρ hρ => ?_)
      have := norm_sub_norm_le (u - s0) (ρ - s0)
      have e : u - s0 - (ρ - s0) = u - ρ := by ring
      rw [e] at this; have := hzs ρ hρ; linarith
    have hfu := hb u huR
    rw [hfac u huR, hfac s0 hs0R, norm_mul, norm_mul] at hfu
    have hpos : 0 < ‖zprod zs s0‖ := norm_pos_iff.mpr hP0
    have : ‖zprod zs s0‖ * ‖h u‖ ≤ ‖zprod zs s0‖ * (Real.exp M * ‖h s0‖) := by
      calc ‖zprod zs s0‖ * ‖h u‖ ≤ ‖zprod zs u‖ * ‖h u‖ := by gcongr
        _ ≤ Real.exp M * (‖zprod zs s0‖ * ‖h s0‖) := hfu
        _ = ‖zprod zs s0‖ * (Real.exp M * ‖h s0‖) := by ring
    exact le_of_mul_le_mul_left this hpos
  -- zero-free lemma for φ u = h (s0 + u)
  set φ : ℂ → ℂ := fun u => h (s0 + u) with hφ
  have hball : ∀ u ∈ Metric.ball (0:ℂ) r2, s0 + u ∈ Metric.closedBall s0 r2 ∧ s0 + u ∈ Metric.ball s0 R := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]; simp; linarith
    · rw [Metric.mem_ball, dist_eq_norm]; simp; linarith
  have hφd : DifferentiableOn ℂ φ (Metric.ball 0 r2) := by
    intro u hu
    exact ((hhd _ (hball u hu).2).comp u ((differentiableAt_const s0).add differentiableAt_id)).differentiableWithinAt
  have hφne : ∀ u ∈ Metric.ball (0:ℂ) r2, φ u ≠ 0 := fun u hu => hhne _ (hball u hu).1
  have hφb : ∀ u ∈ Metric.ball (0:ℂ) r2, ‖φ u‖ ≤ Real.exp M * ‖φ 0‖ := by
    intro u hu
    have := hmax _ (Metric.closedBall_subset_closedBall (by linarith) (hball u hu).1)
    simpa [hφ] using this
  have hzz : ‖z - s0‖ ≤ r1 := hz
  have key := landau_zero_free_0 hr1 h12 hφd hφne hM hφb hzz
  have hdφ : deriv φ (z - s0) = deriv h z := by
    rw [hφ, deriv_comp_const_add]; congr 1; ring
  have hφz : φ (z - s0) = h z := by simp [hφ]
  rw [hdφ, hφz] at key
  -- log-derivative of f
  have hzR : z ∈ Metric.ball s0 R := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hzr2 : z ∈ Metric.closedBall s0 r2 := by rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  have hhz : h z ≠ 0 := hhne z hzr2
  have hPz : zprod zs z ≠ 0 := zprod_ne zs z hzne
  have hev : f =ᶠ[nhds z] (fun w => zprod zs w * h w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzR] with w hw
    exact hfac w (Metric.ball_subset_closedBall hw)
  have hD := zprod_hasDeriv zs h z (hhd z hzR).hasDerivAt hzne hhz
  rw [hev.deriv_eq, hD.deriv, hfac z (Metric.ball_subset_closedBall hzR)]
  have : zprod zs z * h z * ((zs.map (fun ρ => 1 / (z - ρ))).sum + deriv h z / h z) / (zprod zs z * h z)
      - (zs.map (fun ρ => 1 / (z - ρ))).sum = deriv h z / h z := by
    field_simp; ring
  rw [this]; exact key


lemma zprod_norm_le_pow (zs : List ℂ) (s0 : ℂ) (c : ℝ) (hc : 0 ≤ c) (h1 : ∀ ρ ∈ zs, ‖s0 - ρ‖ ≤ c) :
    ‖zprod zs s0‖ ≤ c ^ zs.length := by
  induction zs with
  | nil => simp [zprod]
  | cons a zs ih =>
    rw [zprod_cons, norm_mul, List.length_cons, pow_succ, mul_comm (c ^ _)]
    exact mul_le_mul (h1 a (by simp)) (ih (fun ρ hρ => h1 ρ (by simp [hρ]))) (norm_nonneg _) hc

lemma zprod_norm_ge_pow (zs : List ℂ) (w : ℂ) (c : ℝ) (hc : 0 ≤ c) (h1 : ∀ ρ ∈ zs, c ≤ ‖w - ρ‖) :
    c ^ zs.length ≤ ‖zprod zs w‖ := by
  induction zs with
  | nil => simp [zprod]
  | cons a zs ih =>
    rw [zprod_cons, norm_mul, List.length_cons, pow_succ, mul_comm (c ^ _)]
    exact mul_le_mul (h1 a (by simp)) (ih (fun ρ hρ => h1 ρ (by simp [hρ]))) (pow_nonneg hc _)
      (norm_nonneg _)

/-- Finite Weierstrass division on a disk for an entire function: all zeros in the inner disk
  are divided out, with the number of steps bounded by the growth (a Jensen-type count). -/
theorem factor_exists {f : ℂ → ℂ} {s0 : ℂ} {r2 R M : ℝ} (hr2 : 0 < r2) (h2R : 2 * r2 < R)
    (hf : Differentiable ℂ f) (hf0 : f s0 ≠ 0)
    (hb : ∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖) :
    ∃ zs : List ℂ, ∃ h : ℂ → ℂ, (∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r2) ∧ Differentiable ℂ h ∧
      (∀ w ∈ Metric.closedBall s0 r2, h w ≠ 0) ∧ ∀ w, f w = zprod zs w * h w := by
  have hR : 0 < R := by linarith
  have step : ∀ n : ℕ, (∃ zs : List ℂ, ∃ h : ℂ → ℂ, zs.length = n ∧ (∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r2) ∧
      Differentiable ℂ h ∧ ∀ w, f w = zprod zs w * h w) ∨
      (∃ zs : List ℂ, ∃ h : ℂ → ℂ, (∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r2) ∧ Differentiable ℂ h ∧
      (∀ w ∈ Metric.closedBall s0 r2, h w ≠ 0) ∧ ∀ w, f w = zprod zs w * h w) := by
    intro n
    induction n with
    | zero => left; exact ⟨[], f, rfl, by simp, hf, by simp [zprod]⟩
    | succ n ih =>
      rcases ih with ⟨zs, h, hl, hz, hd, hfac⟩ | hg
      · by_cases hne : ∀ w ∈ Metric.closedBall s0 r2, h w ≠ 0
        · right; exact ⟨zs, h, hz, hd, hne, hfac⟩
        · push_neg at hne
          obtain ⟨ρ, hρ, hρ0⟩ := hne
          left
          refine ⟨ρ :: zs, dslope h ρ, by simp [hl], ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · rw [Metric.mem_closedBall, dist_eq_norm] at hρ; exact hρ
            · exact hz x hx
          · have := (Complex.differentiableOn_dslope (s := Set.univ) (c := ρ) (f := h)
              Filter.univ_mem).mpr hd.differentiableOn
            exact differentiableOn_univ.mp this
          · intro w
            rw [hfac w, zprod_cons]
            have := sub_smul_dslope h ρ w
            rw [hρ0, sub_zero, smul_eq_mul] at this
            rw [← this]; ring
      · right; exact hg
  set q : ℝ := (R - r2) / r2 with hq
  have hq1 : 1 < q := by rw [hq, lt_div_iff₀ hr2]; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.exp M) hq1
  rcases step n with ⟨zs, h, hl, hz, hd, hfac⟩ | hg
  · exfalso
    have hs0R : s0 ∈ Metric.closedBall s0 R := Metric.mem_closedBall_self hR.le
    have hP0 : zprod zs s0 ≠ 0 := by intro h0; apply hf0; rw [hfac s0, h0, zero_mul]
    have hf0p : 0 < ‖f s0‖ := norm_pos_iff.mpr hf0
    have hA : ‖zprod zs s0‖ ≤ r2 ^ n := by
      rw [← hl]; exact zprod_norm_le_pow zs s0 r2 hr2.le (fun ρ hρ => by rw [norm_sub_rev]; exact hz ρ hρ)
    have hRr : 0 < R - r2 := by linarith
    have hmax : ‖h s0‖ ≤ Real.exp M * ‖f s0‖ / (R - r2) ^ n := by
      have hdc : DiffContOnCl ℂ h (Metric.ball s0 R) := hd.diffContOnCl
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc ?_
        (by rw [closure_ball s0 hR.ne']; exact hs0R)
      intro u hu
      rw [frontier_ball s0 hR.ne'] at hu
      have huR : u ∈ Metric.closedBall s0 R := Metric.sphere_subset_closedBall hu
      rw [Metric.mem_sphere, dist_eq_norm] at hu
      have hPu : (R - r2) ^ n ≤ ‖zprod zs u‖ := by
        rw [← hl]
        refine zprod_norm_ge_pow zs u (R - r2) hRr.le (fun ρ hρ => ?_)
        have := norm_sub_norm_le (u - s0) (ρ - s0)
        have e : u - s0 - (ρ - s0) = u - ρ := by ring
        rw [e] at this; have := hz ρ hρ; linarith
      have hfu := hb u huR
      rw [hfac u, norm_mul] at hfu
      rw [le_div_iff₀ (pow_pos hRr n)]
      calc ‖h u‖ * (R - r2) ^ n ≤ ‖h u‖ * ‖zprod zs u‖ := by gcongr
        _ = ‖zprod zs u‖ * ‖h u‖ := by ring
        _ ≤ _ := hfu
    have hfs : ‖f s0‖ ≤ r2 ^ n * (Real.exp M * ‖f s0‖ / (R - r2) ^ n) := by
      calc ‖f s0‖ = ‖zprod zs s0‖ * ‖h s0‖ := by rw [hfac s0, norm_mul]
        _ ≤ _ := mul_le_mul hA hmax (norm_nonneg _) (pow_nonneg hr2.le _)
    have hRq : R - r2 = q * r2 := by rw [hq]; field_simp
    rw [hRq, mul_pow] at hfs
    have hr2n : 0 < r2 ^ n := pow_pos hr2 n
    have hqn : 0 < q ^ n := pow_pos (by linarith) n
    have : r2 ^ n * (Real.exp M * ‖f s0‖ / (q ^ n * r2 ^ n)) = Real.exp M * ‖f s0‖ / q ^ n := by
      field_simp
    rw [this, le_div_iff₀ hqn] at hfs
    nlinarith
  · exact hg


lemma zprod_zero_mem (zs : List ℂ) (w : ℂ) (h : zprod zs w = 0) : w ∈ zs := by
  by_contra hc
  exact zprod_ne zs w (fun ρ hρ hwρ => hc (hwρ ▸ hρ)) h

lemma zprod_mem_zero (zs : List ℂ) (w : ℂ) (h : w ∈ zs) : zprod zs w = 0 := by
  by_contra hc
  induction zs with
  | nil => simp at h
  | cons a zs ih =>
    rw [zprod_cons] at hc
    rcases List.mem_cons.mp h with rfl | h'
    · simp at hc
    · exact ih h' (fun h0 => hc (by rw [h0, mul_zero]))

lemma inv_term_re_nonneg {z ρ : ℂ} (h : ρ.re < z.re) : 0 ≤ (1 / (z - ρ)).re := by
  rw [one_div, Complex.inv_re]
  exact div_nonneg (by simp; linarith) (Complex.normSq_nonneg _)

lemma re_sum_ge (zs : List ℂ) (z : ℂ) (hpos : ∀ ρ ∈ zs, ρ.re < z.re) :
    0 ≤ ((zs.map (fun ρ => 1 / (z - ρ))).sum).re ∧
    ∀ ρ0 ∈ zs, (1 / (z - ρ0)).re ≤ ((zs.map (fun ρ => 1 / (z - ρ))).sum).re := by
  induction zs with
  | nil => simp
  | cons a zs ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun ρ hρ => hpos ρ (by simp [hρ]))
    have ha := inv_term_re_nonneg (hpos a (by simp))
    simp only [List.map_cons, List.sum_cons, Complex.add_re]
    refine ⟨by linarith, fun ρ0 hρ0 => ?_⟩
    rcases List.mem_cons.mp hρ0 with rfl | h'
    · linarith
    · have := ih2 ρ0 h'; linarith

/-- UNCONDITIONAL Landau lemma for entire functions (Titchmarsh 3.9 Lemma α, Re form). -/
theorem landau_entire {f : ℂ → ℂ} {s0 z : ℂ} {r1 r2 R M : ℝ} (hr1 : 0 ≤ r1) (h12 : r1 < r2)
    (h2R : 2 * r2 < R) (hf : Differentiable ℂ f) (hf0 : f s0 ≠ 0) (hM : 0 ≤ M)
    (hb : ∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖)
    (hz : ‖z - s0‖ ≤ r1) (hzeros : ∀ w ∈ Metric.closedBall s0 r2, f w = 0 → w.re < z.re) :
    (-deriv f z / f z).re ≤ 8 * (M + 1) * r2 / (r2 - r1) ^ 2 ∧
    ∀ ρ ∈ Metric.closedBall s0 r2, f ρ = 0 →
      (-deriv f z / f z).re ≤ 8 * (M + 1) * r2 / (r2 - r1) ^ 2 - (1 / (z - ρ)).re := by
  have hr2 : 0 < r2 := by linarith
  obtain ⟨zs, h, hzs, hd, hne, hfac⟩ := factor_exists hr2 h2R hf hf0 hb
  have hzsz : ∀ ρ ∈ zs, ρ.re < z.re := by
    intro ρ hρ
    refine hzeros ρ (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hzs ρ hρ) ?_
    rw [hfac ρ, zprod_mem_zero zs ρ hρ, zero_mul]
  have hzne : ∀ ρ ∈ zs, z ≠ ρ := fun ρ hρ hzρ => by have := hzsz ρ hρ; rw [hzρ] at this; linarith
  have key := landau_factored hr1 h12 h2R.le zs hzs hd.differentiableOn hne (fun w _ => hfac w) hf0 hM hb hz hzne
  set S := (zs.map (fun ρ => 1 / (z - ρ))).sum with hS
  set E := deriv f z / f z - S with hE
  have hre : (-deriv f z / f z).re = -S.re - E.re := by
    have : -deriv f z / f z = -S - E := by rw [hE, neg_div]; ring
    rw [this]; simp
  have hEre : -E.re ≤ 8 * (M + 1) * r2 / (r2 - r1) ^ 2 := by
    have := Complex.abs_re_le_norm E
    have := neg_abs_le E.re
    linarith
  obtain ⟨hS0, hS1⟩ := re_sum_ge zs z hzsz
  refine ⟨by rw [hre]; linarith, fun ρ hρ hρ0 => ?_⟩
  have hmem : ρ ∈ zs := by
    apply zprod_zero_mem
    rw [hfac ρ] at hρ0
    rcases mul_eq_zero.mp hρ0 with h1 | h1
    · exact h1
    · exact absurd h1 (hne ρ hρ)
  have := hS1 ρ hmem
  rw [hre]; linarith


lemma zeta_three_halves_lower (γ : ℝ) (hγ : 2 ≤ |γ|) :
    1 / (81 * |γ|) ≤ ‖riemannZeta ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ := by
  have hq := QL.zeta_quant_lower (σ := 3/2) (by norm_num) γ
  have e1 : (((3/2:ℝ)):ℂ) + Complex.I * γ = (3/2:ℂ) + (γ:ℂ) * Complex.I := by push_cast; ring
  have e2 : (((3/2:ℝ)):ℂ) + 2 * Complex.I * γ = (((3/2:ℝ)):ℂ) + (((2*γ:ℝ)):ℂ) * Complex.I := by
    push_cast; ring
  rw [e1, e2] at hq
  have hγ0 : 0 < |γ| := by linarith
  -- upper bound for ζ(3/2 + 2iγ)
  set s2 : ℂ := (((3/2:ℝ)):ℂ) + (((2*γ:ℝ)):ℂ) * Complex.I with hs2
  have hs2re : s2.re = 3/2 := by simp [hs2]
  have hs2im : s2.im = 2 * γ := by simp [hs2]
  have hs21 : s2 ≠ 1 := by intro h; have := congrArg Complex.re h; rw [hs2re] at this; norm_num at this
  have hg := zeta_growth_raw s2 (by rw [hs2re]; norm_num) hs21
  have hn1 : 2 * |γ| ≤ ‖s2 - 1‖ := by
    have := Complex.abs_im_le_norm (s2 - 1)
    rw [Complex.sub_im, hs2im, Complex.one_im, sub_zero, abs_mul] at this; norm_num at this; linarith
  have hn2 : ‖s2‖ ≤ 3/2 + 2 * |γ| := by
    rw [hs2]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul]; norm_num
  have hz2 : ‖riemannZeta s2‖ ≤ 3 * |γ| := by
    have a : 1 / ‖s2 - 1‖ ≤ 1/4 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [hs2re] at hg
    have b : ‖s2‖ / (3/2) ≤ (3/2 + 2 * |γ|) / (3/2) := by gcongr
    linarith
  set x := ‖riemannZeta ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  have h4 : 1 / 27 ≤ x ^ 4 * (3 * |γ|) := by
    have : ((3/2 - 1) / (3/2) : ℝ) ^ 3 = 1/27 := by norm_num
    rw [this] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left hz2 (by positivity))
  by_contra hc
  push_neg at hc
  have ha : 1 / (81 * |γ|) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hx1 : x ≤ 1 := by linarith
  have hx4 : x ^ 4 ≤ x := by
    have : x ^ 4 = x * x ^ 3 := by ring
    rw [this]; exact mul_le_of_le_one_right hx0 (pow_le_one₀ hx0 hx1)
  have : x ^ 4 * (3 * |γ|) < 1 / 27 := by
    calc x ^ 4 * (3 * |γ|) ≤ x * (3 * |γ|) := by gcongr
      _ < 1 / (81 * |γ|) * (3 * |γ|) := by gcongr
      _ = 1 / 27 := by field_simp; ring
  linarith

lemma gz_disk_bound2 (γ : ℝ) (hγ : 2 ≤ |γ|) :
    ∀ w ∈ Metric.closedBall ((3/2:ℂ) + (γ:ℂ) * Complex.I) (6/5),
      ‖gz w‖ ≤ Real.exp (Real.log (3200 * |γ| ^ 2)) * ‖gz ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  set s0 : ℂ := (3/2:ℂ) + (γ:ℂ) * Complex.I with hs0
  have hγ0 : 0 < |γ| := by linarith
  rw [Real.exp_log (by positivity)]
  have hre := Complex.abs_re_le_norm (w - s0)
  have him := Complex.abs_im_le_norm (w - s0)
  have hre' : (w - s0).re = w.re - 3/2 := by simp [hs0]
  have him' : (w - s0).im = w.im - γ := by simp [hs0]
  rw [hre'] at hre; rw [him'] at him
  have hwre1 : 3/10 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
  have hwim : 4/5 ≤ |w.im| := by
    have h1 : |γ| ≤ |w.im| + |w.im - γ| := by
      have := abs_sub_abs_le_abs_sub γ w.im
      rw [abs_sub_comm γ w.im] at this; linarith
    linarith
  have hw1 : w ≠ 1 := by
    intro h; rw [h] at hwim; simp at hwim; linarith
  have hnw : ‖w‖ ≤ |γ| + 3 := by
    have h1 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
      have := norm_add_le s0 (w - s0); simpa using this
    have h2 : ‖s0‖ ≤ 3/2 + |γ| := by
      rw [hs0]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
    linarith
  have hwm1 : 4/5 ≤ ‖w - 1‖ := by
    have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
  have hwm1' : ‖w - 1‖ ≤ 3 * |γ| := by
    have := norm_sub_le w 1; rw [norm_one] at this; linarith
  have hz := zeta_growth_raw w (by linarith) hw1
  have hz2 : ‖riemannZeta w‖ ≤ 13 * |γ| := by
    have a : 1 / ‖w - 1‖ ≤ 5/4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have b : ‖w‖ / w.re ≤ 10/3 * (|γ| + 3) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ ‖w‖ := norm_nonneg _
      nlinarith
    linarith
  have hg : ‖gz w‖ ≤ 3 * |γ| * (13 * |γ|) := by
    rw [gz_of_ne hw1, norm_mul]
    exact mul_le_mul hwm1' hz2 (norm_nonneg _) (by linarith)
  have hs01 : s0 ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0] at this; norm_num at this
  have hn1 : |γ| ≤ ‖s0 - 1‖ := by
    have := Complex.abs_im_le_norm (s0 - 1); simpa [hs0] using this
  have hgs0 : |γ| * (1 / (81 * |γ|)) ≤ ‖gz s0‖ := by
    rw [gz_of_ne hs01, norm_mul]
    exact mul_le_mul hn1 (zeta_three_halves_lower γ hγ) (by positivity) (norm_nonneg _)
  have hgs0' : 1 / 81 ≤ ‖gz s0‖ := by
    have : |γ| * (1 / (81 * |γ|)) = 1 / 81 := by field_simp
    linarith
  calc ‖gz w‖ ≤ 3 * |γ| * (13 * |γ|) := hg
    _ ≤ 3200 * |γ| ^ 2 * (1 / 81) := by nlinarith
    _ ≤ 3200 * |γ| ^ 2 * ‖gz s0‖ := by gcongr


lemma log_bounds2 (γ : ℝ) (hγ : 2 ≤ |γ|) :
    1/2 ≤ Real.log |γ| ∧ 0 ≤ Real.log (3200 * |γ| ^ 2) ∧
      Real.log (3200 * |γ| ^ 2) + 1 ≤ 22 * Real.log |γ| := by
  have hl2 : 1/2 ≤ Real.log |γ| := by
    have := Real.log_le_log (by norm_num) hγ
    have := Real.log_two_gt_d9; linarith
  have hγ0 : 0 < |γ| := by linarith
  refine ⟨hl2, Real.log_nonneg (by nlinarith), ?_⟩
  have h3200 : Real.log 3200 < 9 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (by linarith : (2.7:ℝ) ≤ Real.exp 1) 9]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; linarith

lemma zeta_landau_core : ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
      ≤ C * Real.log |γ| ∧
    ∀ β : ℝ, |3/2 - β| ≤ 11/20 → β < σ → riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
      (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C * Real.log |γ| - 1 / (σ - β) := by
  refine ⟨1760 * 22 + 1, by norm_num, ?_⟩
  intro γ hγ σ hσ1 hσ2
  set s0 : ℂ := (3/2:ℂ) + (γ:ℂ) * Complex.I with hs0
  set z : ℂ := (σ:ℂ) + (γ:ℂ) * Complex.I with hz
  obtain ⟨hl2, hM0, hlM⟩ := log_bounds2 γ hγ
  have hγ0 : 0 < |γ| := by linarith
  have hs01 : s0 ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0] at this; norm_num at this
  have hgs0 : gz s0 ≠ 0 := by
    rw [gz_of_ne hs01]
    refine mul_ne_zero (sub_ne_zero.mpr hs01) (riemannZeta_ne_zero_of_one_le_re ?_)
    simp [hs0]; norm_num
  have hzs : z - s0 = ((σ - 3/2 : ℝ) : ℂ) := by rw [hz, hs0]; push_cast; ring
  have hzd : ‖z - s0‖ ≤ 1/2 := by
    rw [hzs, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall s0 (11/20), gz w = 0 → w.re < z.re := by
    intro w _ hw0
    obtain ⟨_, hzw⟩ := gz_zero hw0
    rw [hzre]
    by_contra hc
    exact riemannZeta_ne_zero_of_one_le_re (by linarith) hzw
  obtain ⟨hA, hB⟩ := landau_entire (r1 := 1/2) (r2 := 11/20) (R := 6/5) (by norm_num) (by norm_num)
    (by norm_num) gz_differentiable hgs0 hM0 (gz_disk_bound2 γ hγ) hzd hzeros
  have hconst : (8 * (Real.log (3200 * |γ| ^ 2) + 1) * (11/20) / (11/20 - 1/2) ^ 2 : ℝ)
      = 1760 * (Real.log (3200 * |γ| ^ 2) + 1) := by norm_num; ring
  rw [hconst] at hA hB
  have hz1 : z ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [hz] at this; rw [this] at hγ; simp at hγ; linarith
  have hzz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hzre]; linarith)
  have hrel := gz_logderiv hz1 hzz
  have hlog : (-deriv riemannZeta z / riemannZeta z).re = (-deriv gz z / gz z).re + (1 / (z - 1)).re := by
    rw [hrel]; simp
  have hr1 : (1 / (z - 1)).re ≤ 1/2 := by
    have h1 : |γ| ≤ ‖z - 1‖ := by
      have := Complex.abs_im_le_norm (z - 1); simpa [hz] using this
    have h2 : (1 / (z - 1)).re ≤ ‖1 / (z - 1)‖ := Complex.re_le_norm _
    rw [norm_div, norm_one] at h2
    have h3 : 1 / ‖z - 1‖ ≤ 1/2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hKM : 1760 * (Real.log (3200 * |γ| ^ 2) + 1) ≤ 1760 * 22 * Real.log |γ| := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [hlog]; nlinarith
  · intro β hβ hβσ hβz
    set ρ : ℂ := (β:ℂ) + (γ:ℂ) * Complex.I with hρ
    have hρs : ρ - s0 = ((β - 3/2 : ℝ) : ℂ) := by rw [hρ, hs0]; push_cast; ring
    have hρm : ρ ∈ Metric.closedBall s0 (11/20) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hρs, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hβ
    have hρ0 : gz ρ = 0 := by
      have hρ1 : ρ ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp [hρ] at this; rw [this] at hγ; simp at hγ; linarith
      rw [gz_of_ne hρ1, hβz, mul_zero]
    have hb := hB ρ hρm hρ0
    have hzr : z - ρ = ((σ - β : ℝ) : ℂ) := by rw [hz, hρ]; push_cast; ring
    have hre1 : (1 / (z - ρ)).re = 1 / (σ - β) := by
      rw [hzr, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre1] at hb
    rw [hlog]; nlinarith

theorem zetaHyp3b_proof : ZetaHyp3b := by
  obtain ⟨C, _, hC⟩ := zeta_landau_core
  exact ⟨C, fun γ hγ σ h1 h2 => (hC γ hγ σ h1 h2).1⟩

theorem zetaHyp3_proof : ZetaHyp3 := by
  obtain ⟨C, hC0, hC⟩ := zeta_landau_core
  refine ⟨C + 40, fun γ hγ σ β h1 h2 hβσ hβz => ?_⟩
  obtain ⟨hl2, _, _⟩ := log_bounds2 γ hγ
  obtain ⟨hA, hB⟩ := hC γ hγ σ h1 h2
  by_cases hβ : |3/2 - β| ≤ 11/20
  · have := hB β hβ hβσ hβz
    have : 0 ≤ 40 * Real.log |γ| := by linarith
    nlinarith
  · have hβ' : β < 19/20 := by
      by_contra hc; push_neg at hc
      exact hβ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hpos : 0 < σ - β := by linarith
    have hinv : 1 / (σ - β) ≤ 20 := by
      rw [div_le_iff₀ hpos]; linarith
    nlinarith

/-- The classical de la Vallée-Poussin zero-free region, UNCONDITIONAL. -/
theorem zeta_zero_free_region :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_region_of_hyp3 zetaHyp3_proof zetaHyp3b_proof

end DV
namespace KK
open Complex

noncomputable def emD (a : ℝ) (s : ℂ) : ℂ :=
  (((a:ℝ):ℂ) ^ (1 - s) - (((a + 1 : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) - (((a + 1 : ℝ)) : ℂ) ^ (-s)

theorem emD_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emD a s = s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set F : ℝ → ℂ := fun u => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s) - (u : ℂ) ^ (1 - s) / (1 - s)
  have hF : ∀ x ∈ Set.uIcc a (a+1), HasDerivAt F (-s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have d0 : HasDerivAt (fun u : ℝ => (((u - a : ℝ)) : ℂ)) 1 x := by
      have := ((hasDerivAt_id x).sub_const a).ofReal_comp
      simpa using this
    have := (d0.mul d1).sub (d2.div_const (1 - s))
    convert this using 1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    have e1 : (1 - s - 1) = -s := by ring
    have e2 : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * x := by
      rw [show -s = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]; ring_nf
    rw [e1, e2]
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => -s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  have key : s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) = F a - F (a+1) := by
    linear_combination (-1 : ℂ) * hI
  rw [key]
  simp only [F, emD]
  have : (s - 1) = -(1 - s) := by ring
  rw [this]
  field_simp
  push_cast
  ring_nf

theorem emI_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (u : ℝ) (hu : u ∈ Set.Icc a (a+1)) :
    ‖(((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-(s.re + 1)) := by
  have hup : 0 < u := lt_of_lt_of_le ha hu.1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hu.1])]
  have : (-s - 1).re = -(s.re + 1) := by simp; ring
  rw [this]
  have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
  nlinarith [hu.2]

theorem emD_bound_tele (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => emI_pt a ha s u ⟨hu.1.le, hu.2⟩)) ?_
  · refine hle.trans (le_of_eq ?_)
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
    have : -(s.re + 1) + 1 = -s.re := by ring
    rw [this]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt

theorem emD_bound_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
    (C := a ^ (-(s.re + 1)))
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)) (by
      intro u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      refine (emI_pt a ha s u ⟨hu.1.le, hu.2⟩).trans ?_
      exact Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith))
  refine this.trans (le_of_eq ?_)
  rw [show a + 1 - a = 1 by ring]; simp

open Filter Topology

theorem tele_tsum {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (l : E)
    (hs : Summable (fun n => f n - f (n+1))) (h : Tendsto f atTop (𝓝 l)) :
    ∑' n, (f n - f (n+1)) = f 0 - l := by
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => ∑ i ∈ Finset.range n, (f i - f (i+1))) atTop (𝓝 (f 0 - l)) := by
    simp_rw [Finset.sum_range_sub']; exact tendsto_const_nhds.sub h
  exact tendsto_nhds_unique h1 h2

theorem rpow_tend_zero (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ((N:ℝ) + k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hσ).comp h1

theorem tele_real (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) ∧
    ∑' k : ℕ, (((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) = (N:ℝ) ^ (-σ) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hnn : ∀ k : ℕ, 0 ≤ ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ) := by
    intro k
    have : ((N:ℝ) + (k+1:ℕ)) ^ (-σ) ≤ ((N:ℝ) + k) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    linarith
  have hsum : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    apply summable_of_sum_range_le hnn (c := (N:ℝ) ^ (-σ))
    intro n
    have := Finset.sum_range_sub' (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) n
    rw [this]
    simp only [Nat.cast_zero, add_zero, sub_le_self_iff]
    positivity
  refine ⟨hsum, ?_⟩
  have := tele_tsum (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) 0 hsum (rpow_tend_zero N hN σ hσ)
  simpa using this

noncomputable def emTail (N : ℕ) (s : ℂ) : ℂ := ∑' k : ℕ, emD ((N:ℝ) + k) s

theorem emD_shift_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) (k : ℕ) :
    ‖emD ((N:ℝ) + k) s‖ ≤ ‖s‖ / s.re * (((N:ℝ) + k) ^ (-s.re) - ((N:ℝ) + (k+1:ℕ)) ^ (-s.re)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := emD_bound_tele ((N:ℝ) + k) (by positivity) s hs0 hs
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [show (N:ℝ) + (k + 1) = (N:ℝ) + k + 1 by ring]
  field_simp

theorem emTail_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emD ((N:ℝ) + k) s) :=
  Summable.of_norm_bounded ((tele_real N hN s.re hs0).1.mul_left (‖s‖ / s.re))
    (emD_shift_bound N hN s hs0 hs)

/-- R2: the tail bound. -/
theorem emTail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ ≤ ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum (emD_shift_bound N hN s hs0 hs) (emTail_summable N hN s hs0 hs).norm
    (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

noncomputable def emMain (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) - emTail N s

theorem em_of_one_lt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = emMain N s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hfs : Summable f := by
    have := (Complex.summable_one_div_nat_cpow.2 hs)
    exact (summable_nat_add_iff 1).2 this |>.congr (fun n => by simp [hf])
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsplit := hfs.sum_add_tsum_nat_add N
  set B : ℕ → ℂ := fun k => ((((N:ℝ) + k + 1 : ℝ)) : ℂ) ^ (-s) with hB
  have hBf : ∀ k : ℕ, B k = f (k + N) := by
    intro k
    simp only [hB, hf]
    rw [Complex.cpow_neg]; push_cast; rw [one_div]; ring_nf
  have hBs : Summable B := ((summable_nat_add_iff N).2 hfs).congr (fun k => (hBf k).symm)
  set g : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (1 - s) / (s - 1) with hg
  have hD : ∀ k : ℕ, emD ((N:ℝ) + k) s = (g k - g (k+1)) - B k := by
    intro k
    simp only [emD, hg, hB]
    push_cast
    rw [sub_div]; ring_nf
  have hDs := emTail_summable N hN s hs0 hs1
  have hAs : Summable (fun k => g k - g (k+1)) :=
    (hDs.add hBs).congr (fun k => by rw [hD k]; ring)
  have hgt : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ k : ℕ, ‖g k‖ = ((N:ℝ) + k) ^ (-(s.re - 1)) / ‖s - 1‖ := by
      intro k
      simp only [hg]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      congr 2; simp
    simp_rw [e]
    have := (rpow_tend_zero N hN (s.re - 1) (by linarith)).div_const ‖s - 1‖
    simpa using this
  have hA := tele_tsum g 0 hAs hgt
  have hT : emTail N s = (∑' k, (g k - g (k+1))) - ∑' k, B k := by
    unfold emTail
    rw [← hAs.tsum_sub hBs]
    exact tsum_congr hD
  have hBsum : ∑' k, B k = ∑' k, f (k + N) := tsum_congr hBf
  unfold emMain
  rw [hT, hA, hBsum, hz]
  simp only [hg, sub_zero]
  push_cast
  simp only [add_zero]
  linear_combination (-1 : ℂ) * hsplit
theorem halfplane_ne_one_preconnected : IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  have hA : IsPreconnected {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected)
  have hB : IsPreconnected {z : ℂ | 0 < z.re ∧ z.im < 0} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected)
  have hC : IsPreconnected {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  have hD : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hCA := hC.union (1/2 + Complex.I) (by norm_num) (by norm_num) hA
  have hCAB := hCA.union (1/2 - Complex.I) (Or.inl (by norm_num)) (by norm_num) hB
  have hall := hCAB.union (2 + Complex.I) (by simp only [Set.mem_union, Set.mem_setOf_eq]; norm_num) (by norm_num) hD
  convert hall using 1
  ext z
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_union]
  constructor
  · rintro ⟨h0, h1⟩
    rcases lt_trichotomy z.re 1 with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨h0, h⟩))
    · rcases lt_trichotomy z.im 0 with i | i | i
      · exact Or.inl (Or.inr ⟨h0, i⟩)
      · exact absurd (Complex.ext (by simpa using h) (by simpa using i)) h1
      · exact Or.inl (Or.inl (Or.inr ⟨h0, i⟩))
    · exact Or.inr h
  · rintro (((⟨h0, h⟩ | ⟨h0, h⟩) | ⟨h0, h⟩) | h)
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩

theorem emTail_diff (N : ℕ) (hN : 1 ≤ N) : DifferentiableOn ℂ (emTail N) ({s : ℂ | 0 < s.re} \ {1}) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  intro z hz
  have hz0 : 0 < z.re := hz.1
  have hz1 : z ≠ 1 := hz.2
  set δ := z.re / 2
  set R := ‖z‖ + 1
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < R} \ {1}
  have hU : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)).sdiff isClosed_singleton
  have hzU : z ∈ U := ⟨⟨by simp only [δ]; linarith, by simp only [R]; linarith⟩, hz1⟩
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : Summable (fun k : ℕ => R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
    apply Summable.mul_left
    have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  have hd : DifferentiableOn ℂ (emTail N) U := by
    apply differentiableOn_tsum_of_summable_norm hsum
    · intro k s hs
      have hs1 : s ≠ 1 := hs.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      have hpos1 : (0:ℝ) < (N:ℝ) + k + 1 := by positivity
      unfold emD
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · refine DifferentiableAt.div ?_ (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hs1)
        · apply DifferentiableAt.sub
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos.ne'))
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos1.ne'))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hpos1.ne'))
    · exact hU
    · intro k s hs
      have hsre : δ < s.re := hs.1.1
      have hR : ‖s‖ < R := hs.1.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      refine (emD_bound_pt ((N:ℝ) + k) hpos s (by linarith) hs.2).trans ?_
      have e1 : ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ ((N:ℝ) + k) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
      have e2 : ((N:ℝ) + k) ^ (-(δ + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hp : 0 ≤ ((N:ℝ) + k) ^ (-(s.re + 1)) := by positivity
      calc ‖s‖ * ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ R * ((N:ℝ) + k) ^ (-(s.re + 1)) := by gcongr
        _ ≤ R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
          have : 0 ≤ R := le_trans (norm_nonneg _) hR.le
          gcongr; exact e1.trans e2
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- R1: first-order Euler–Maclaurin on Re s > 0, s ≠ 1. -/
theorem zeta_euler_maclaurin (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
      - ∑' k : ℕ, emD ((N:ℝ) + k) s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hg : AnalyticOnNhd ℂ (emMain N) ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hN0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have dS : DifferentiableAt ℂ (fun s : ℂ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s) z := by
      apply DifferentiableAt.fun_sum
      intro n _
      apply DifferentiableAt.div (differentiableAt_const _)
      · exact differentiableAt_id.const_cpow (Or.inl (by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'))
      · intro h
        rw [Complex.cpow_eq_zero_iff] at h
        have hn : ((n:ℂ) + 1) ≠ 0 := by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'
        exact hn h.1
    have dP : DifferentiableAt ℂ (fun s : ℂ => (N : ℂ) ^ (1 - s) / (s - 1)) z :=
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hN0)).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hz1)
    have dT : DifferentiableAt ℂ (emTail N) z :=
      (emTail_diff N hN z hz).differentiableAt (hU.mem_nhds hz)
    exact ((dS.add dP).sub dT).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ riemannZeta ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hev : Filter.EventuallyEq (nhds (2:ℂ)) riemannZeta (emMain N) := by
    have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto (2 : ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
    filter_upwards [this] with z hz
    exact em_of_one_lt N hN z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg halfplane_ne_one_preconnected
    (show (2:ℂ) ∈ ({s : ℂ | 0 < s.re} \ {1}) from ⟨by simp, by norm_num⟩) hev ⟨h0, h1⟩

/-- R4: the certified-check criterion. -/
theorem zeta_ne_zero_of_main_gt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ * (N:ℝ) ^ (-s.re) / s.re <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hb := emTail_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) = emTail N s := by
    unfold emTail; linear_combination -e
  rw [this] at h
  linarith

theorem emD_bound_strict (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ < ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at hs0)
  rw [emD_integral a ha s hs, norm_mul]
  apply mul_lt_mul_of_pos_left _ hsn
  have hc1 : ContinuousOn (fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact ((continuousAt_id.sub continuousAt_const).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt
  have hc2 : ContinuousOn (fun u : ℝ => u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]))
    (hc1.intervalIntegrable_of_Icc (by linarith))
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show a < a + 1 by linarith) hc1 hc2
    (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
      nlinarith [hu.2])
    ⟨a, ⟨le_rfl, by linarith⟩, by simp; positivity⟩
  refine lt_of_le_of_lt hle (lt_of_lt_of_le hlt (le_of_eq ?_))
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have : -(s.re + 1) + 1 = -s.re := by ring
  rw [this]
  field_simp
  ring

theorem emTail_bound_strict (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ < ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold emTail
  refine lt_of_le_of_lt (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm) ?_
  have h0 : ‖emD ((N:ℝ) + (0:ℕ)) s‖ <
      ‖s‖ / s.re * (((N:ℝ) + (0:ℕ)) ^ (-s.re) - ((N:ℝ) + (0+1:ℕ)) ^ (-s.re)) := by
    have := emD_bound_strict ((N:ℝ) + (0:ℕ)) (by simp; linarith) s hs0 hs
    refine this.trans_le (le_of_eq ?_)
    push_cast; ring_nf
  refine lt_of_lt_of_le (Summable.tsum_lt_tsum (i := 0) (emD_shift_bound N hN s hs0 hs) h0
    (emTail_summable N hN s hs0 hs).norm (ht.1.mul_left _)) (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

/-- R3 (general form): ζ(s) ≠ 0 when 0 < Re s, s ≠ 1 and ‖s - 1‖ ≤ Re s. -/
theorem zeta_ne_zero_of_norm_sub_one_le (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ ≤ s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_bound_strict 1 le_rfl s h0 h1
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1]
    field_simp
    ring
  rw [hT, norm_div] at hb
  simp at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_lt_div_iff₀ hn1 h0] at hb
  nlinarith

/-- R3 (THE CARVE): a parabola-shaped zero-free region inside Q. -/
theorem zeta_ne_zero_parabola (s : ℂ) (h1 : 1 / 2 < s.re) (h2 : s.re < 1)
    (h3 : s.im ^ 2 ≤ 2 * s.re - 1) : riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_norm_sub_one_le s (by linarith) hs1
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hn := norm_nonneg (s - 1)
  nlinarith


theorem emD_bound_half (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * (a ^ (-(s.re + 1)) / 2) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * a ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]
      have h1 : u ^ (-(s.re + 1)) ≤ a ^ (-(s.re + 1)) :=
        Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)
      have h2 : 0 ≤ u - a := by linarith [hu.1]
      exact mul_le_mul_of_nonneg_left h1 h2))
    (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _)
  refine hle.trans (le_of_eq ?_)
  have hI : ∫ x in a..(a+1), (x - a) = 1/2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => x)]
    simp [integral_id]
  rw [intervalIntegral.integral_mul_const, hI]
  ring

theorem p32_tele (n : ℝ) (hn : 1 ≤ n) :
    (n + 1) ^ (-(3/2:ℝ)) ≤ 2 * (n ^ (-(1/2:ℝ)) - (n + 1) ^ (-(1/2:ℝ))) := by
  have hc : ContinuousOn (fun u : ℝ => u ^ (-(3/2:ℝ))) (Set.uIcc n (n+1)) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := by linarith [hu.1]
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show n ≤ n + 1 by linarith)
    (intervalIntegrable_const (c := (n + 1) ^ (-(3/2:ℝ)))) hc.intervalIntegrable
    (fun u hu => Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2 (by norm_num))
  rw [intervalIntegral.integral_const, integral_rpow (Or.inr ⟨by norm_num, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)] at hmono
  have e : -(3/2:ℝ) + 1 = -(1/2) := by norm_num
  rw [e] at hmono
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hmono
  linarith

theorem sum32 : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(3/2:ℝ))) ∧
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(3/2:ℝ)) ≤ 1 + 2 ^ (-(3/2:ℝ)) + 2 * 2 ^ (-(1/2:ℝ)) := by
  have hs : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(3/2:ℝ))) := by
    have h := (Real.summable_nat_rpow (p := -(3/2:ℝ))).2 (by norm_num)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  refine ⟨hs, ?_⟩
  have ht := tele_real 2 (by norm_num) (1/2) (by norm_num)
  have hsplit := hs.sum_add_tsum_nat_add 2
  have hb : ∀ k : ℕ, ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(3/2:ℝ)) ≤
      2 * (((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - 2 * (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := p32_tele ((2:ℝ) + k) (by linarith)
    have e1 : (((k + 2 : ℕ) : ℝ)) + 1 = (2:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((2:ℕ):ℝ) + (k+1:ℕ)) = (2:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((2:ℕ):ℝ) + k) = (2:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3]
    linarith
  have hs2 : Summable (fun k : ℕ => ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(3/2:ℝ))) :=
    (summable_nat_add_iff 2).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 ((ht.1.mul_left 2).congr (fun k => by ring))
  have hR : ∑' k : ℕ, (2 * (((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - 2 * (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ)))
      = 2 * 2 ^ (-(1/2:ℝ)) := by
    have : (fun k : ℕ => 2 * (((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - 2 * (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ)))
        = fun k : ℕ => 2 * ((((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ))) := by
      funext k; ring
    rw [this, tsum_mul_left, ht.2]; push_cast; ring
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(3/2:ℝ)) = 1 := by simp
  have f1 : (((1:ℕ):ℝ) + 1) ^ (-(3/2:ℝ)) = 2 ^ (-(3/2:ℝ)) := by norm_num
  rw [f0, f1]
  linarith

theorem emTail_one_bound (s : ℂ) (h : 1/2 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 2 ^ (-(3/2:ℝ)) + 2 * 2 ^ (-(1/2:ℝ))) / 2) := by
  have h0 : 0 < s.re := by linarith
  have hS := sum32
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(3/2:ℝ))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    have : ((k:ℝ) + 1) ^ (-(s.re + 1)) ≤ ((k:ℝ) + 1) ^ (-(3/2:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hn := norm_nonneg s
    nlinarith
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  have := hS.2
  nlinarith

theorem two_rpow_facts : 0 < (2:ℝ) ^ (-(1/2:ℝ)) ∧ ((2:ℝ) ^ (-(1/2:ℝ))) ^ 2 = 1/2 ∧
    (2:ℝ) ^ (-(3/2:ℝ)) = (2:ℝ) ^ (-(1/2:ℝ)) / 2 := by
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  · rw [show (-(3/2:ℝ)) = -(1/2) + -1 by norm_num, Real.rpow_add (by norm_num)]
    norm_num
    ring

/-- First certified zero-free rectangle of the core: 1/2 < σ < 1, |t| ≤ 1/2. -/
theorem core_zero_free_low (s : ℂ) (h1 : 1/2 < s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 1/2) :
    riemannZeta s ≠ 0 := by
  intro hz
  have h0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  have e := zeta_euler_maclaurin 1 le_rfl s h0 hs1
  rw [hz] at e
  have hb := emTail_one_bound s h1 hs1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  obtain ⟨hr0, hr2, hr3⟩ := two_rpow_facts
  rw [hr3] at hb
  set r := (2:ℝ) ^ (-(1/2:ℝ))
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  have hK : 1 ≤ ‖s - 1‖ * ((1 + r / 2 + 2 * r) / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * ((1 + r / 2 + 2 * r) / 2))) hsn
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have him : s.im ^ 2 ≤ 1/4 := by
    have := abs_le.1 h4; nlinarith
  have hle : ‖s - 1‖ ≤ r := by
    have : ‖s - 1‖ ^ 2 ≤ r ^ 2 := by rw [hsq, hr2]; nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr0.le (by norm_num)).1 this
  have hr34 : r < 3/4 := by nlinarith
  nlinarith


theorem pgen_tele (σ : ℝ) (hσ : 0 < σ) (n : ℝ) (hn : 1 ≤ n) :
    (n + 1) ^ (-(σ+1)) ≤ (n ^ (-σ) - (n + 1) ^ (-σ)) / σ := by
  have hc : ContinuousOn (fun u : ℝ => u ^ (-(σ+1))) (Set.uIcc n (n+1)) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := by linarith [hu.1]
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show n ≤ n + 1 by linarith)
    (intervalIntegrable_const (c := (n + 1) ^ (-(σ+1)))) hc.intervalIntegrable
    (fun u hu => Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2 (by linarith))
  rw [intervalIntegral.integral_const, integral_rpow (Or.inr ⟨by intro h; linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)] at hmono
  have e : -(σ+1) + 1 = -σ := by ring
  rw [e] at hmono
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hmono
  have e2 : ((n + 1) ^ (-σ) - n ^ (-σ)) / (-σ) = (n ^ (-σ) - (n + 1) ^ (-σ)) / σ := by
    rw [div_neg, ← neg_div, neg_sub]
  linarith

theorem sumgen (σ : ℝ) (hσ : 0 < σ) : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(σ+1))) ∧
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(σ+1)) ≤ 1 + 1 / σ := by
  have hs : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(σ+1))) := by
    have h := (Real.summable_nat_rpow (p := -(σ+1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  refine ⟨hs, ?_⟩
  have ht := tele_real 1 le_rfl σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 1
  have hb : ∀ k : ℕ, ((((k + 1 : ℕ) : ℝ)) + 1) ^ (-(σ+1)) ≤
      1 / σ * ((((1:ℕ):ℝ) + k) ^ (-σ) - (((1:ℕ):ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((1:ℝ) + k) (by linarith)
    have e1 : (((k + 1 : ℕ) : ℝ)) + 1 = (1:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((1:ℕ):ℝ) + (k+1:ℕ)) = (1:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((1:ℕ):ℝ) + k) = (1:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3]
    rw [one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((((k + 1 : ℕ) : ℝ)) + 1) ^ (-(σ+1))) :=
    (summable_nat_add_iff 1).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(σ+1)) = 1 := by simp
  rw [f0]
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hle
  linarith

theorem emTail_one_bound_gen (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 1 / s.re) / 2) := by
  have hS := sumgen s.re h0
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(s.re+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    apply le_of_eq; ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  have := hS.2
  nlinarith

/-- Zero-free disc criterion: ζ(s) ≠ 0 when 0 < σ and ‖s - 1‖ (σ+1) < 2σ. -/
theorem zeta_ne_zero_of_disc (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ * (s.re + 1) < 2 * s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_one_bound_gen s h0 h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  have hK : 1 ≤ ‖s - 1‖ * ((1 + 1 / s.re) / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * ((1 + 1 / s.re) / 2))) hsn
  have e2 : ‖s - 1‖ * ((1 + 1 / s.re) / 2) = ‖s - 1‖ * (s.re + 1) / (2 * s.re) := by
    field_simp
  rw [e2, le_div_iff₀ (by linarith)] at hK
  linarith

theorem disc_of_sq (s : ℂ) (h0 : 0 < s.re)
    (h : ((s.re - 1) ^ 2 + s.im ^ 2) * (s.re + 1) ^ 2 < (2 * s.re) ^ 2) :
    ‖s - 1‖ * (s.re + 1) < 2 * s.re := by
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hp : 0 ≤ ‖s - 1‖ * (s.re + 1) := mul_nonneg (norm_nonneg _) (by linarith)
  have : (‖s - 1‖ * (s.re + 1)) ^ 2 < (2 * s.re) ^ 2 := by rw [mul_pow, hsq]; exact h
  exact (pow_lt_pow_iff_left₀ hp (by linarith) (by norm_num)).1 this

/-- Carve: 3/4 ≤ σ < 1, |t| ≤ 4/5 is zero-free. -/
theorem core_zero_free_34 (s : ℂ) (h1 : 3/4 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 4/5) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc s (by linarith) hs1
  apply disc_of_sq s (by linarith)
  have ht : s.im ^ 2 ≤ 16/25 := by have := abs_le.1 h4; nlinarith
  have hA : 0 ≤ (s.re + 1) ^ 2 := sq_nonneg _
  have hB : ((s.re - 1) ^ 2 + s.im ^ 2) * (s.re + 1) ^ 2 ≤ ((s.re - 1) ^ 2 + 16/25) * (s.re + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hA
  have hC : ((s.re - 1) ^ 2 + 16/25) * (s.re + 1) ^ 2 < (2 * s.re) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)) (sub_nonneg.2 h1)]
  linarith


theorem sumgen2 (σ : ℝ) (hσ : 0 < σ) :
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(σ+1)) ≤ 1 + 2 ^ (-(σ+1)) + 2 ^ (-σ) / σ := by
  have hs := (sumgen σ hσ).1
  have ht := tele_real 2 (by norm_num) σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 2
  have hb : ∀ k : ℕ, ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(σ+1)) ≤
      1 / σ * ((((2:ℕ):ℝ) + k) ^ (-σ) - (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((2:ℝ) + k) (by linarith)
    have e1 : (((k + 2 : ℕ) : ℝ)) + 1 = (2:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((2:ℕ):ℝ) + (k+1:ℕ)) = (2:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((2:ℕ):ℝ) + k) = (2:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3, one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(σ+1))) :=
    (summable_nat_add_iff 2).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(σ+1)) = 1 := by simp
  have f1 : (((1:ℕ):ℝ) + 1) ^ (-(σ+1)) = 2 ^ (-(σ+1)) := by norm_num
  rw [f0, f1]
  have : 1 / σ * ((2:ℕ):ℝ) ^ (-σ) = 2 ^ (-σ) / σ := by push_cast; ring
  linarith

theorem emTail_one_bound_gen2 (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) / 2) := by
  have hS := sumgen s.re h0
  have hS2 := sumgen2 s.re h0
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(s.re+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    apply le_of_eq; ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  nlinarith

/-- Sharper disc criterion: ‖s - 1‖ (1 + 2^-(σ+1) + 2^-σ/σ) < 2 ⇒ ζ(s) ≠ 0. -/
theorem zeta_ne_zero_of_disc2 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) < 2) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_one_bound_gen2 s h0 h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  set K := 1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re
  have hK : 1 ≤ ‖s - 1‖ * (K / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * (K / 2))) hsn
  linarith

theorem two_rpow_34 : (2:ℝ) ^ (-(3/4:ℝ)) ≤ 3/5 := by
  have hp : 0 < (2:ℝ) ^ (-(3/4:ℝ)) := by positivity
  have h4 : ((2:ℝ) ^ (-(3/4:ℝ))) ^ 4 = 1/8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (4:ℕ) ≠ 0)
  rw [h4] at this; norm_num at this

theorem K_le_34 (σ : ℝ) (hσ : 3/4 ≤ σ) : 1 + (2:ℝ) ^ (-(σ+1)) + 2 ^ (-σ) / σ ≤ 21/10 := by
  have hx : (2:ℝ) ^ (-σ) ≤ 3/5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_34
  have hx0 : 0 < (2:ℝ) ^ (-σ) := by positivity
  have e : (2:ℝ) ^ (-(σ+1)) = 2 ^ (-σ) / 2 := by
    rw [show -(σ+1) = -σ + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  rw [e]
  have : 2 ^ (-σ) / σ ≤ 4/5 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- Carve: 3/4 ≤ σ < 1, |t| ≤ 9/10 is zero-free. -/
theorem core_zero_free_34_910 (s : ℂ) (h1 : 3/4 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 9/10) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc2 s (by linarith) hs1
  have hK := K_le_34 s.re h1
  have hK0 : 0 < 1 + (2:ℝ) ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re := by
    have : 0 < (2:ℝ) ^ (-(s.re+1)) := by positivity
    have : 0 < (2:ℝ) ^ (-s.re) / s.re := by apply div_pos (by positivity) (by linarith)
    linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 81/100 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 20/21 := by
    have : ‖s - 1‖ ^ 2 < (20/21) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (21/10) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 20/21 * (21/10) := by nlinarith
    _ = 2 := by norm_num

/-- Carve: 9/10 ≤ σ < 1, |t| ≤ 1 is zero-free. -/
theorem core_zero_free_910_1 (s : ℂ) (h1 : 9/10 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 1) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc2 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 3/5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_34
  have hx0 : 0 < (2:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 2 ^ (-s.re) / s.re ≤ 2/3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re ≤ 59/30 := by rw [e]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 1 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 101/100 := by
    have : ‖s - 1‖ ^ 2 < (101/100) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (59/30) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 101/100 * (59/30) := by nlinarith
    _ < 2 := by norm_num


theorem two_rpow_35 : (2:ℝ) ^ (-(3/5:ℝ)) ≤ 33/50 := by
  have hp : 0 < (2:ℝ) ^ (-(3/5:ℝ)) := by positivity
  have h5 : ((2:ℝ) ^ (-(3/5:ℝ))) ^ 5 = 1/8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (5:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

/-- Carve: 3/5 ≤ σ < 1, |t| ≤ 7/10 is zero-free. -/
theorem core_zero_free_35_710 (s : ℂ) (h1 : 3/5 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 7/10) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc2 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 33/50 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_35
  have hx0 : 0 < (2:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 2 ^ (-s.re) / s.re ≤ 11/10 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re ≤ 243/100 := by rw [e]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 49/100 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 81/100 := by
    have : ‖s - 1‖ ^ 2 < (81/100) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (243/100) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 81/100 * (243/100) := by nlinarith
    _ < 2 := by norm_num


theorem sumgen3 (σ : ℝ) (hσ : 0 < σ) :
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(σ+1)) ≤ 1 + 2 ^ (-(σ+1)) + 3 ^ (-(σ+1)) + 3 ^ (-σ) / σ := by
  have hs := (sumgen σ hσ).1
  have ht := tele_real 3 (by norm_num) σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 3
  have hb : ∀ k : ℕ, ((((k + 3 : ℕ) : ℝ)) + 1) ^ (-(σ+1)) ≤
      1 / σ * ((((3:ℕ):ℝ) + k) ^ (-σ) - (((3:ℕ):ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((3:ℝ) + k) (by linarith)
    have e1 : (((k + 3 : ℕ) : ℝ)) + 1 = (3:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((3:ℕ):ℝ) + (k+1:ℕ)) = (3:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((3:ℕ):ℝ) + k) = (3:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3, one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((((k + 3 : ℕ) : ℝ)) + 1) ^ (-(σ+1))) :=
    (summable_nat_add_iff 3).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(σ+1)) = 1 := by simp
  have f1 : (((1:ℕ):ℝ) + 1) ^ (-(σ+1)) = 2 ^ (-(σ+1)) := by norm_num
  have f2 : (((2:ℕ):ℝ) + 1) ^ (-(σ+1)) = 3 ^ (-(σ+1)) := by norm_num
  rw [f0, f1, f2]
  have : 1 / σ * ((3:ℕ):ℝ) ^ (-σ) = 3 ^ (-σ) / σ := by push_cast; ring
  linarith

theorem emTail_one_bound_gen3 (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) / 2) := by
  have hS := sumgen s.re h0
  have hS3 := sumgen3 s.re h0
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(s.re+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    apply le_of_eq; ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  nlinarith

theorem zeta_ne_zero_of_disc3 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) < 2) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_one_bound_gen3 s h0 h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  set K := 1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re
  have hK : 1 ≤ ‖s - 1‖ * (K / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * (K / 2))) hsn
  linarith

theorem two_rpow_910 : (2:ℝ) ^ (-(9/10:ℝ)) ≤ 536/1000 := by
  have hp : 0 < (2:ℝ) ^ (-(9/10:ℝ)) := by positivity
  have h5 : ((2:ℝ) ^ (-(9/10:ℝ))) ^ 10 = 1/512 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (10:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

theorem three_rpow_910 : (3:ℝ) ^ (-(9/10:ℝ)) ≤ 373/1000 := by
  have hp : 0 < (3:ℝ) ^ (-(9/10:ℝ)) := by positivity
  have h5 : ((3:ℝ) ^ (-(9/10:ℝ))) ^ 10 = 1/19683 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (10:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

/-- Carve: 9/10 ≤ σ < 1, |t| ≤ 11/10 is zero-free. -/
theorem core_zero_free_910_1110 (s : ℂ) (h1 : 9/10 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 11/10) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc3 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 536/1000 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_910
  have hy : (3:ℝ) ^ (-s.re) ≤ 373/1000 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans three_rpow_910
  have hy0 : 0 < (3:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have e3 : (3:ℝ) ^ (-(s.re+1)) = 3 ^ (-s.re) / 3 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 3 ^ (-s.re) / s.re ≤ 415/1000 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re ≤ 1808/1000 := by
    rw [e, e3]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 121/100 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 1105/1000 := by
    have : ‖s - 1‖ ^ 2 < (1105/1000) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (1808/1000) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 1105/1000 * (1808/1000) := by nlinarith
    _ < 2 := by norm_num


theorem three_rpow_34 : (3:ℝ) ^ (-(3/4:ℝ)) ≤ 44/100 := by
  have hp : 0 < (3:ℝ) ^ (-(3/4:ℝ)) := by positivity
  have h5 : ((3:ℝ) ^ (-(3/4:ℝ))) ^ 4 = 1/27 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (4:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

/-- Carve: 3/4 ≤ σ < 1, |t| ≤ 19/20 is zero-free. -/
theorem core_zero_free_34_1920 (s : ℂ) (h1 : 3/4 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 19/20) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc3 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 3/5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_34
  have hy : (3:ℝ) ^ (-s.re) ≤ 44/100 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans three_rpow_34
  have hy0 : 0 < (3:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have e3 : (3:ℝ) ^ (-(s.re+1)) = 3 ^ (-s.re) / 3 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 3 ^ (-s.re) / s.re ≤ 44/75 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re ≤ 2034/1000 := by
    rw [e, e3]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 361/400 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 983/1000 := by
    have : ‖s - 1‖ ^ 2 < (983/1000) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (2034/1000) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 983/1000 * (2034/1000) := by nlinarith
    _ < 2 := by norm_num


theorem shiftsum (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-(σ+1))) ∧
    ∑' k : ℕ, ((N:ℝ) + k) ^ (-(σ+1)) ≤ (N:ℝ) ^ (-(σ+1)) + (N:ℝ) ^ (-σ) / σ := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-(σ+1))) := by
    have h := (Real.summable_nat_rpow (p := -(σ+1))).2 (by linarith)
    have := (summable_nat_add_iff N).2 h
    refine this.congr (fun k => ?_)
    push_cast; ring_nf
  refine ⟨hs, ?_⟩
  have ht := tele_real N hN σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 1
  have hb : ∀ k : ℕ, ((N:ℝ) + ((k + 1 : ℕ) : ℝ)) ^ (-(σ+1)) ≤
      1 / σ * (((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((N:ℝ) + k) (by linarith)
    have e1 : (N:ℝ) + ((k + 1 : ℕ) : ℝ) = (N:ℝ) + k + 1 := by push_cast; ring
    rw [e1, one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((N:ℝ) + ((k + 1 : ℕ) : ℝ)) ^ (-(σ+1))) :=
    (summable_nat_add_iff 1).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_one]
  simp only [Nat.cast_zero, add_zero]
  have : 1 / σ * (N:ℝ) ^ (-σ) = (N:ℝ) ^ (-σ) / σ := by ring
  linarith

theorem emTail_half_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ ≤ ‖s‖ / 2 * ((N:ℝ) ^ (-(s.re+1)) + (N:ℝ) ^ (-s.re) / s.re) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hS := shiftsum N hN s.re h0
  have hb : ∀ k : ℕ, ‖emD ((N:ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((N:ℝ) + k) ^ (-(s.re+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half ((N:ℝ) + k) (by linarith) s h0 hs).trans (le_of_eq ?_)
    ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable N hN s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable N hN s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn : 0 ≤ ‖s‖ / 2 := by positivity
  exact mul_le_mul_of_nonneg_left hS.2 hn

/-- Sharper certificate criterion (half-bound tail), any N ≥ 1. -/
theorem zeta_ne_zero_of_main_half (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ / 2 * ((N:ℝ) ^ (-(s.re+1)) + (N:ℝ) ^ (-s.re) / s.re) <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hb := emTail_half_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) = emTail N s := by
    unfold emTail; linear_combination -e
  rw [this] at h
  linarith


theorem log2_cast : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]; norm_num

theorem two_cpow_neg_re (s : ℂ) :
    ((2:ℂ) ^ (-s)).re = (2:ℝ) ^ (-s.re) * Real.cos (s.im * Real.log 2) := by
  rw [Complex.cpow_def_of_ne_zero (two_ne_zero), log2_cast, Complex.exp_re]
  have e1 : (((Real.log 2 : ℝ) : ℂ) * -s).re = Real.log 2 * -s.re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]; ring
  have e2 : (((Real.log 2 : ℝ) : ℂ) * -s).im = -(s.im * Real.log 2) := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]; ring
  rw [e1, e2, Real.cos_neg, Real.rpow_def_of_pos (by norm_num)]

theorem two_cpow_neg_im (s : ℂ) :
    ((2:ℂ) ^ (-s)).im = -((2:ℝ) ^ (-s.re) * Real.sin (s.im * Real.log 2)) := by
  rw [Complex.cpow_def_of_ne_zero (two_ne_zero), log2_cast, Complex.exp_im]
  have e1 : (((Real.log 2 : ℝ) : ℂ) * -s).re = Real.log 2 * -s.re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]; ring
  have e2 : (((Real.log 2 : ℝ) : ℂ) * -s).im = -(s.im * Real.log 2) := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]; ring
  rw [e1, e2, Real.sin_neg, Real.rpow_def_of_pos (by norm_num)]; ring

theorem main2_eq (s : ℂ) (h1 : s ≠ 1) :
    ∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s + ((2:ℕ) : ℂ) ^ (1 - s) / (s - 1)
      = ((s - 1) + (2:ℂ) ^ (-s) * (s + 1)) / (s - 1) := by
  have hs : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have h2 : (2:ℂ) ^ (1 - s) = 2 * (2:ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have h3 : 1 / (2:ℂ) ^ s = (2:ℂ) ^ (-s) := by rw [Complex.cpow_neg, one_div]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, zero_add,
    Complex.one_cpow, Nat.cast_ofNat]
  rw [show (1:ℂ) + 1 = 2 by norm_num, h3, h2]
  field_simp
  ring


theorem box910_poly (σ t x c sn : ℝ) (h1 : 9/10 ≤ σ) (h2 : σ ≤ 1) (h3 : 11/10 ≤ t) (h4 : t ≤ 6/5)
    (h5 : 1/2 ≤ x) (h6 : x ≤ 536/1000) (hc : 654/1000 ≤ c) (hs0 : 0 ≤ sn) (hs1 : sn ≤ 832/1000)
    (hcs : c ^ 2 + sn ^ 2 = 1) :
    (σ^2+t^2)*((σ-1)^2+t^2)*x^2*(1/2+1/σ)^2/4 <
      (σ - 1 + x*c*(σ+1) + x*sn*t)^2 + (t + x*c*t - x*sn*(σ+1))^2 := by
  have hσ0 : 0 < σ := by linarith
  have ht2 : t^2 ≤ 36/25 := by nlinarith [mul_nonneg (sub_nonneg.2 h4) (by linarith : (0:ℝ) ≤ t + 6/5)]
  have ht1 : 121/100 ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.2 h3) (by linarith : (0:ℝ) ≤ t + 11/10)]
  have hs2 : (σ-1)^2 ≤ 1/100 := by nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1)]
  have hs3 : 81/100 ≤ σ^2 := by nlinarith
  have hs4 : σ^2 ≤ 1 := by nlinarith
  have hR : (σ - 1 + x*c*(σ+1) + x*sn*t)^2 + (t + x*c*t - x*sn*(σ+1))^2 =
      (σ-1)^2+t^2 + x^2*((σ+1)^2+t^2) + 2*x*(c*(σ^2-1+t^2)) - 4*(x*sn*t) := by
    linear_combination (x^2*((σ+1)^2+t^2)) * hcs
  have a1 : 121/100 ≤ (σ-1)^2+t^2 := by have := sq_nonneg (σ-1); linarith
  have b1 : 1/4 * (482/100) ≤ x^2*((σ+1)^2+t^2) := by
    apply mul_le_mul (by nlinarith) (by nlinarith [sq_nonneg (σ+1)]) (by norm_num) (by positivity)
  have q1 : 102/100 ≤ σ^2-1+t^2 := by linarith
  have c1 : 654/1000 * (102/100) ≤ c*(σ^2-1+t^2) :=
    mul_le_mul hc q1 (by norm_num) (by linarith)
  have c2 : 1/2 * (654/1000 * (102/100)) ≤ x*(c*(σ^2-1+t^2)) :=
    mul_le_mul h5 c1 (by norm_num) (by linarith)
  have d1 : x*sn*t ≤ 536/1000*(832/1000)*(6/5) := by
    apply mul_le_mul (mul_le_mul h6 hs1 hs0 (by norm_num)) h4 (by linarith) (by positivity)
  have hL : (σ^2+t^2)*((σ-1)^2+t^2)*x^2*(1/2+1/σ)^2/4 ≤
      (61/25)*(29/20)*(536/1000)^2*(1/2+1/(9/10))^2/4 := by
    have e1 : σ^2+t^2 ≤ 61/25 := by linarith
    have e2 : (σ-1)^2+t^2 ≤ 29/20 := by linarith
    have e3 : x^2 ≤ (536/1000)^2 := pow_le_pow_left₀ (by linarith) h6 2
    have e4 : 1/σ ≤ 1/(9/10) := one_div_le_one_div_of_le (by norm_num) h1
    have e5 : (1/2+1/σ)^2 ≤ (1/2+1/(9/10))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have p1 : 0 ≤ (σ-1)^2+t^2 := by positivity
    have p2 : 0 ≤ x^2 := by positivity
    have p3 : 0 ≤ (1/2+1/σ)^2 := by positivity
    have f1 := mul_le_mul e1 e2 p1 (by norm_num)
    have f2 := mul_le_mul f1 e3 p2 (by norm_num)
    have f3 := mul_le_mul f2 e5 p3 (by norm_num)
    linarith
  rw [hR]
  have : 2*x*(c*(σ^2-1+t^2)) = 2*(x*(c*(σ^2-1+t^2))) := by ring
  rw [this]
  norm_num at hL ⊢
  linarith

/-- First N = 2 Euler–Maclaurin certified box: 9/10 ≤ σ < 1, 11/10 ≤ t ≤ 6/5 is zero-free. -/
theorem core_zero_free_910_box (s : ℂ) (h1 : 9/10 ≤ s.re) (h2 : s.re < 1)
    (h3 : 11/10 ≤ s.im) (h4 : s.im ≤ 6/5) : riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  have h0 : 0 < s.re := by linarith
  apply zeta_ne_zero_of_main_half 2 (by norm_num) s h0 hs1
  rw [main2_eq s hs1, norm_div, lt_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs1))]
  set x := (2:ℝ) ^ (-s.re) with hxdef
  set y := s.im * Real.log 2 with hydef
  have hx1 : x ≤ 536/1000 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_910
  have hx0 : 1/2 ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) (show (-1:ℝ) ≤ -s.re by linarith)
    rw [Real.rpow_neg_one] at this; linarith
  have hl := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy0 : 0 ≤ y := by rw [hydef]; positivity
  have hy1 : y ≤ 8318/10000 := by rw [hydef]; nlinarith
  have hc : 654/1000 ≤ Real.cos y := by
    have := Real.one_sub_sq_div_two_le_cos (x := y); nlinarith
  have hsn0 : 0 ≤ Real.sin y :=
    Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_gt_three])
  have hsn1 : Real.sin y ≤ 832/1000 := (Real.sin_le hy0).trans (by linarith)
  have hcs : Real.cos y ^ 2 + Real.sin y ^ 2 = 1 := Real.cos_sq_add_sin_sq y
  have hre : ((s - 1) + (2:ℂ) ^ (-s) * (s + 1)).re =
      s.re - 1 + x * Real.cos y * (s.re + 1) + x * Real.sin y * s.im := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_im,
      Complex.one_im, two_cpow_neg_re, two_cpow_neg_im]
    rw [← hxdef, ← hydef]; ring
  have him : ((s - 1) + (2:ℂ) ^ (-s) * (s + 1)).im =
      s.im + x * Real.cos y * s.im - x * Real.sin y * (s.re + 1) := by
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_re,
      Complex.one_re, two_cpow_neg_re, two_cpow_neg_im]
    rw [← hxdef, ← hydef]; ring
  have hP : ‖(s - 1) + (2:ℂ) ^ (-s) * (s + 1)‖ ^ 2 =
      (s.re - 1 + x * Real.cos y * (s.re + 1) + x * Real.sin y * s.im) ^ 2 +
      (s.im + x * Real.cos y * s.im - x * Real.sin y * (s.re + 1)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hn : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn1 : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have e2 : ((2:ℕ):ℝ) ^ (-(s.re+1)) = x / 2 := by
    rw [hxdef, show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have e3 : ((2:ℕ):ℝ) ^ (-s.re) = x := by rw [hxdef]; norm_num
  rw [e2, e3]
  have hpos : 0 ≤ ‖s‖ / 2 * (x / 2 + x / s.re) * ‖s - 1‖ := by positivity
  have key := box910_poly s.re s.im x (Real.cos y) (Real.sin y) h1 h2.le h3 h4 hx0 hx1 hc hsn0 hsn1 hcs
  have hsq : (‖s‖ / 2 * (x / 2 + x / s.re) * ‖s - 1‖) ^ 2 <
      ‖(s - 1) + (2:ℂ) ^ (-s) * (s + 1)‖ ^ 2 := by
    rw [hP]
    have : (‖s‖ / 2 * (x / 2 + x / s.re) * ‖s - 1‖) ^ 2 =
        (s.re^2+s.im^2)*((s.re-1)^2+s.im^2)*x^2*(1/2+1/s.re)^2/4 := by
      rw [← hn, ← hn1]; ring
    rw [this]; exact key
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq


set_option maxHeartbeats 2000000 in
theorem box_poly_gen (σ t x c sn t0 t1 cm sx : ℝ) (h1 : 9/10 ≤ σ) (h2 : σ ≤ 1)
    (h3 : t0 ≤ t) (h4 : t ≤ t1) (ht0 : 1 ≤ t0)
    (h5 : 1/2 ≤ x) (h6 : x ≤ 536/1000) (hc : cm ≤ c) (hcm : 0 ≤ cm) (hs0 : 0 ≤ sn) (hs1 : sn ≤ sx)
    (hcs : c ^ 2 + sn ^ 2 = 1)
    (hnum : (1+t1^2)*(1/100+t1^2)*(536/1000)^2*(1/2+1/(9/10))^2/4 <
      t0^2 + 1/4*((19/10)^2+t0^2) + 2*(1/2)*(cm*(81/100-1+t0^2)) - 4*(536/1000*sx*t1)) :
    (σ^2+t^2)*((σ-1)^2+t^2)*x^2*(1/2+1/σ)^2/4 <
      (σ - 1 + x*c*(σ+1) + x*sn*t)^2 + (t + x*c*t - x*sn*(σ+1))^2 := by
  have hσ0 : 0 < σ := by linarith
  have ht : 0 ≤ t := by linarith
  have ht2 : t^2 ≤ t1^2 := pow_le_pow_left₀ ht h4 2
  have ht1 : t0^2 ≤ t^2 := pow_le_pow_left₀ (by linarith) h3 2
  have hs2 : (σ-1)^2 ≤ 1/100 := by nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1)]
  have hs3 : 81/100 ≤ σ^2 := by nlinarith
  have hs4 : σ^2 ≤ 1 := by nlinarith
  have hR : (σ - 1 + x*c*(σ+1) + x*sn*t)^2 + (t + x*c*t - x*sn*(σ+1))^2 =
      (σ-1)^2+t^2 + x^2*((σ+1)^2+t^2) + 2*x*(c*(σ^2-1+t^2)) - 4*(x*sn*t) := by
    linear_combination (x^2*((σ+1)^2+t^2)) * hcs
  have a1 : t0^2 ≤ (σ-1)^2+t^2 := by have := sq_nonneg (σ-1); linarith
  have b1 : 1/4 * ((19/10)^2+t0^2) ≤ x^2*((σ+1)^2+t^2) := by
    apply mul_le_mul (by nlinarith) (by nlinarith [sq_nonneg (σ+1)]) (by positivity) (by positivity)
  have q0 : 0 ≤ 81/100-1+t0^2 := by nlinarith
  have q1 : 81/100-1+t0^2 ≤ σ^2-1+t^2 := by linarith
  have c1 : cm*(81/100-1+t0^2) ≤ c*(σ^2-1+t^2) :=
    mul_le_mul hc q1 q0 (by linarith)
  have c2 : 1/2 * (cm*(81/100-1+t0^2)) ≤ x*(c*(σ^2-1+t^2)) :=
    mul_le_mul h5 c1 (by positivity) (by linarith)
  have d1 : x*sn*t ≤ 536/1000*sx*t1 := by
    apply mul_le_mul (mul_le_mul h6 hs1 hs0 (by norm_num)) h4 ht (mul_nonneg (by norm_num) (hs0.trans hs1))
  have hL : (σ^2+t^2)*((σ-1)^2+t^2)*x^2*(1/2+1/σ)^2/4 ≤
      (1+t1^2)*(1/100+t1^2)*(536/1000)^2*(1/2+1/(9/10))^2/4 := by
    have e1 : σ^2+t^2 ≤ 1+t1^2 := by linarith
    have e2 : (σ-1)^2+t^2 ≤ 1/100+t1^2 := by linarith
    have e3 : x^2 ≤ (536/1000)^2 := pow_le_pow_left₀ (by linarith) h6 2
    have e4 : 1/σ ≤ 1/(9/10) := one_div_le_one_div_of_le (by norm_num) h1
    have e5 : (1/2+1/σ)^2 ≤ (1/2+1/(9/10))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have p1 : 0 ≤ (σ-1)^2+t^2 := by positivity
    have p2 : 0 ≤ x^2 := by positivity
    have p3 : 0 ≤ (1/2+1/σ)^2 := by positivity
    have f1 := mul_le_mul e1 e2 p1 (by positivity)
    have f2 := mul_le_mul f1 e3 p2 (by positivity)
    have f3 := mul_le_mul f2 e5 p3 (by positivity)
    exact div_le_div_of_nonneg_right f3 (by norm_num)
  rw [hR]
  have : 2*x*(c*(σ^2-1+t^2)) = 2*(x*(c*(σ^2-1+t^2))) := by ring
  rw [this]
  linarith

/- Generic N = 2 certified box at 9/10 ≤ σ < 1, t0 ≤ t ≤ t1, discharged by one numeric check. -/
set_option maxHeartbeats 2000000 in
theorem box910_gen (t0 t1 : ℝ) (ht0 : 1 ≤ t0) (ht1 : t1 ≤ 2)
    (hnum : (1+t1^2)*(1/100+t1^2)*(536/1000)^2*(1/2+1/(9/10))^2/4 <
      t0^2 + 1/4*((19/10)^2+t0^2) + 2*(1/2)*((1 - (t1*(6931471808/10^10))^2/2)*(81/100-1+t0^2))
        - 4*(536/1000*(t1*(6931471808/10^10))*t1))
    (s : ℂ) (h1 : 9/10 ≤ s.re) (h2 : s.re < 1) (h3 : t0 ≤ s.im) (h4 : s.im ≤ t1) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  have h0 : 0 < s.re := by linarith
  apply zeta_ne_zero_of_main_half 2 (by norm_num) s h0 hs1
  rw [main2_eq s hs1, norm_div, lt_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs1))]
  set x := (2:ℝ) ^ (-s.re) with hxdef
  set y := s.im * Real.log 2 with hydef
  have hx1 : x ≤ 536/1000 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_910
  have hx0 : 1/2 ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) (show (-1:ℝ) ≤ -s.re by linarith)
    rw [Real.rpow_neg_one] at this; linarith
  have hl := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy0 : 0 ≤ y := by rw [hydef]; apply mul_nonneg (by linarith) hl0.le
  have hY : y ≤ t1 * (6931471808/10^10) := by
    rw [hydef]; apply mul_le_mul h4 (by linarith) hl0.le (by linarith)
  have hY2 : t1 * (6931471808/10^10) ≤ 14/10 := by nlinarith
  have hc : 1 - (t1*(6931471808/10^10))^2/2 ≤ Real.cos y := by
    have := Real.one_sub_sq_div_two_le_cos (x := y)
    have : y^2 ≤ (t1*(6931471808/10^10))^2 := pow_le_pow_left₀ hy0 hY 2
    linarith
  have hcm : 0 ≤ 1 - (t1*(6931471808/10^10))^2/2 := by
    have : 0 ≤ t1*(6931471808/10^10) := hy0.trans hY
    nlinarith
  have hsn0 : 0 ≤ Real.sin y :=
    Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_gt_three])
  have hsn1 : Real.sin y ≤ t1*(6931471808/10^10) := (Real.sin_le hy0).trans hY
  have hcs : Real.cos y ^ 2 + Real.sin y ^ 2 = 1 := Real.cos_sq_add_sin_sq y
  have hre : ((s - 1) + (2:ℂ) ^ (-s) * (s + 1)).re =
      s.re - 1 + x * Real.cos y * (s.re + 1) + x * Real.sin y * s.im := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_im,
      Complex.one_im, two_cpow_neg_re, two_cpow_neg_im]
    rw [← hxdef, ← hydef]; ring
  have him : ((s - 1) + (2:ℂ) ^ (-s) * (s + 1)).im =
      s.im + x * Real.cos y * s.im - x * Real.sin y * (s.re + 1) := by
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_re,
      Complex.one_re, two_cpow_neg_re, two_cpow_neg_im]
    rw [← hxdef, ← hydef]; ring
  have hP : ‖(s - 1) + (2:ℂ) ^ (-s) * (s + 1)‖ ^ 2 =
      (s.re - 1 + x * Real.cos y * (s.re + 1) + x * Real.sin y * s.im) ^ 2 +
      (s.im + x * Real.cos y * s.im - x * Real.sin y * (s.re + 1)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hn : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn1 : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have e2 : ((2:ℕ):ℝ) ^ (-(s.re+1)) = x / 2 := by
    rw [hxdef, show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have e3 : ((2:ℕ):ℝ) ^ (-s.re) = x := by rw [hxdef]; norm_num
  rw [e2, e3]
  have hpos : 0 ≤ ‖s‖ / 2 * (x / 2 + x / s.re) * ‖s - 1‖ := by positivity
  have key := box_poly_gen s.re s.im x (Real.cos y) (Real.sin y) t0 t1 _ _ h1 h2.le h3 h4 ht0
    hx0 hx1 hc hcm hsn0 hsn1 hcs hnum
  have hsq : (‖s‖ / 2 * (x / 2 + x / s.re) * ‖s - 1‖) ^ 2 <
      ‖(s - 1) + (2:ℂ) ^ (-s) * (s + 1)‖ ^ 2 := by
    rw [hP]
    have : (‖s‖ / 2 * (x / 2 + x / s.re) * ‖s - 1‖) ^ 2 =
        (s.re^2+s.im^2)*((s.re-1)^2+s.im^2)*x^2*(1/2+1/s.re)^2/4 := by
      rw [← hn, ← hn1]; ring
    rw [this]; exact key
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- Box-cover: 9/10 ≤ σ < 1, 0 ≤ t ≤ 7/5 is zero-free (N=1 disc below 11/10, five N=2 boxes above). -/
theorem core_zero_free_910_75 (s : ℂ) (h1 : 9/10 ≤ s.re) (h2 : s.re < 1) (h3 : 0 ≤ s.im)
    (h4 : s.im ≤ 7/5) : riemannZeta s ≠ 0 := by
  rcases le_or_gt s.im (11/10) with ha | ha
  · exact core_zero_free_910_1110 s h1 h2 (by rw [abs_of_nonneg h3]; exact ha)
  rcases le_or_gt s.im (6/5) with hb | hb
  · exact core_zero_free_910_box s h1 h2 ha.le hb
  rcases le_or_gt s.im (5/4) with hc | hc
  · exact box910_gen (6/5) (5/4) (by norm_num) (by norm_num) (by norm_num) s h1 h2 hb.le hc
  rcases le_or_gt s.im (13/10) with hd | hd
  · exact box910_gen (5/4) (13/10) (by norm_num) (by norm_num) (by norm_num) s h1 h2 hc.le hd
  rcases le_or_gt s.im (27/20) with he | he
  · exact box910_gen (13/10) (27/20) (by norm_num) (by norm_num) (by norm_num) s h1 h2 hd.le he
  · exact box910_gen (27/20) (7/5) (by norm_num) (by norm_num) (by norm_num) s h1 h2 he.le h4

end KK

/-- RH reduced to: the core above Im 24/25, outside the N=2 box-cover [9/10,1) x [0,7/5],
    and outside the de la Vallee-Poussin region (Im >= 2, Re > 1 - c / log Im). -/
theorem rh_iff_fold12 : ∃ c : ℝ, 0 < c ∧ (RiemannHypothesis ↔ ∀ s : ℂ, 1/2 < s.re → s.re < 1 →
    24/25 < s.im → (s.re < 9/10 ∨ 7/5 < s.im) → (s.im < 2 ∨ s.re ≤ 1 - c / Real.log s.im) →
    riemannZeta s ≠ 0) := by
  obtain ⟨c, hc, hD⟩ := DV.zeta_zero_free_region
  refine ⟨c, hc, ?_⟩
  rw [rh_iff_quarter]
  constructor
  · intro h s h1 h2 h3 _ _
    exact h s h1 h2 (by linarith)
  · intro h s h1 h2 h3
    rcases le_or_gt s.im (24/25) with hl | hg
    · exact RC.EM.rc_full_shot_1 s h1 h2 h3 hl
    by_cases hA : s.re < 9/10 ∨ 7/5 < s.im
    · by_cases hB : s.im < 2 ∨ s.re ≤ 1 - c / Real.log s.im
      · exact h s h1 h2 hg hA hB
      · push_neg at hB
        have hz := hD s.re s.im (by rw [abs_of_pos h3]; exact hB.1) (by rw [abs_of_pos h3]; exact hB.2)
        rwa [Complex.re_add_im] at hz
    · push_neg at hA
      exact KK.core_zero_free_910_75 s hA.1 h2 h3.le hA.2


theorem kk_full_shot_12 : RiemannHypothesis := by
  obtain ⟨c, hc, hiff⟩ := rh_iff_fold12
  rw [hiff]
  intro s h1 h2 h3 hA hB
  done
