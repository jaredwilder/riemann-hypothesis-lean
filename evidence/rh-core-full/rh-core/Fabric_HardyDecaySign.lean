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

theorem Gammaℝ_conj (s : ℂ) :
    Complex.Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Complex.Gammaℝ s) := by
  have hpi : ((Real.pi : ℝ) : ℂ) ^ (starRingEnd ℂ (-s / 2))
      = starRingEnd ℂ (((Real.pi : ℝ) : ℂ) ^ (-s / 2)) := by
    rw [Complex.cpow_conj _ _ (by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
      exact Real.pi_pos.ne), Complex.conj_ofReal]
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, ← hpi, ← Complex.Gamma_conj]
  simp only [map_div₀, map_neg, map_ofNat]

lemma cc_xi_eq_mul {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
  have h0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  rw [riemannZeta_def_of_ne_zero h0, div_mul_cancel₀ _ hΓ]

lemma cc_xi_conj_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta s) := by
  have hc : 1 < (starRingEnd ℂ s).re := by simpa using hs
  rw [cc_xi_eq_mul hc, cc_xi_eq_mul hs, riemannZeta_conj, Gammaℝ_conj, map_mul]

lemma cc_xi0_eventually :
    Filter.EventuallyEq (nhds (2 : ℂ))
      (fun z => starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ z))) completedRiemannZeta₀ := by
  have hev : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
    (Complex.continuous_re.tendsto (2 : ℂ)).eventually
      (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
  filter_upwards [hev] with z hz
  have hc := cc_xi_conj_of_one_lt hz
  have e1 := completedRiemannZeta_eq (starRingEnd ℂ z)
  rw [hc] at e1
  have key : completedRiemannZeta₀ (starRingEnd ℂ z)
      = starRingEnd ℂ (completedRiemannZeta z) + 1 / starRingEnd ℂ z
        + 1 / (1 - starRingEnd ℂ z) := by
    linear_combination -e1
  have e2 := completedRiemannZeta_eq z
  have hfin : starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ z))
      = completedRiemannZeta z + 1 / z + 1 / (1 - z) := by
    rw [key]
    simp only [map_add, map_div₀, map_one, map_sub, Complex.conj_conj]
  show starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ z)) = completedRiemannZeta₀ z
  rw [hfin]
  linear_combination e2

lemma cc_xi0_conj_diff :
    DifferentiableOn ℂ
      (fun z => starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ z))) Set.univ := by
  intro s _
  have hd := differentiable_completedZeta₀ (starRingEnd ℂ s)
  have h := hd.conj_conj
  rw [Complex.conj_conj] at h
  exact h.differentiableWithinAt

theorem cc_xi0_conj (s : ℂ) :
    completedRiemannZeta₀ (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta₀ s) := by
  have hB : AnalyticOnNhd ℂ completedRiemannZeta₀ Set.univ :=
    (differentiable_completedZeta₀.differentiableOn).analyticOnNhd isOpen_univ
  have hA : AnalyticOnNhd ℂ
      (fun z => starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ z))) Set.univ :=
    cc_xi0_conj_diff.analyticOnNhd isOpen_univ
  have hEq : Set.EqOn (fun z => starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ z)))
      completedRiemannZeta₀ Set.univ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hA hB isPreconnected_univ
      (Set.mem_univ 2) cc_xi0_eventually
  have h2 : starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ s))
      = completedRiemannZeta₀ s := hEq (Set.mem_univ s)
  have h3 := congrArg (starRingEnd ℂ) h2
  rwa [Complex.conj_conj] at h3

theorem completedRiemannZeta_conj (s : ℂ) :
    completedRiemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta s) := by
  simp only [completedRiemannZeta_eq, map_sub, map_div₀, map_one, cc_xi0_conj]


theorem completedRiemannZeta_critical_line_real (t : ℝ) :
    (completedRiemannZeta (1/2 + t * Complex.I)).im = 0 := by
  have hs : starRingEnd ℂ (1/2 + (t : ℂ) * Complex.I) = 1 - (1/2 + (t : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp <;> norm_num
  have h1 := completedRiemannZeta_conj (1/2 + (t : ℂ) * Complex.I)
  rw [hs, completedRiemannZeta_one_sub] at h1
  exact Complex.conj_eq_iff_im.mp h1.symm


theorem completedRiemannZeta_real_axis (x : ℝ) :
    (completedRiemannZeta (x : ℂ)).im = 0 := by
  have h := completedRiemannZeta_conj (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm


theorem completedRiemannZeta_zero_four_fold {s : ℂ} (h : completedRiemannZeta s = 0) :
    completedRiemannZeta (1 - starRingEnd ℂ s) = 0 := by
  rw [completedRiemannZeta_one_sub, completedRiemannZeta_conj, h, map_zero]


/-! ## Hardy bridge: the real function Xi on the critical line -/

noncomputable def Xi (t : ℝ) : ℝ := (completedRiemannZeta (1/2 + t * Complex.I)).re

theorem Xi_ofReal_eq (t : ℝ) :
    completedRiemannZeta (1/2 + (t : ℂ) * Complex.I) = (Xi t : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    rfl
  · rw [Complex.ofReal_im]
    exact completedRiemannZeta_critical_line_real t


theorem line_re (t : ℝ) : (1/2 + (t : ℂ) * Complex.I).re = 1/2 := by
  simp

theorem line_ne_zero (t : ℝ) : (1/2 + (t : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [line_re] at this
  norm_num at this

theorem line_one_ne (t : ℝ) : (1 - (1/2 + (t : ℂ) * Complex.I)) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [Complex.sub_re, Complex.one_re, line_re] at this
  norm_num at this

theorem Xi_continuous : Continuous Xi := by
  have hL : Continuous (fun t : ℝ => (1/2 + (t : ℂ) * Complex.I)) := by fun_prop
  have hz : Continuous (fun t : ℝ => completedRiemannZeta (1/2 + (t : ℂ) * Complex.I)) := by
    have h0 : Continuous (fun t : ℝ => completedRiemannZeta₀ (1/2 + (t : ℂ) * Complex.I)) :=
      differentiable_completedZeta₀.continuous.comp hL
    have h1 : Continuous (fun t : ℝ => 1 / (1/2 + (t : ℂ) * Complex.I)) :=
      continuous_const.div hL (fun t => line_ne_zero t)
    have h2 : Continuous (fun t : ℝ => 1 / (1 - (1/2 + (t : ℂ) * Complex.I))) :=
      continuous_const.div (continuous_const.sub hL) (fun t => line_one_ne t)
    have heq : (fun t : ℝ => completedRiemannZeta (1/2 + (t : ℂ) * Complex.I))
        = fun t : ℝ => completedRiemannZeta₀ (1/2 + (t : ℂ) * Complex.I)
            - 1 / (1/2 + (t : ℂ) * Complex.I) - 1 / (1 - (1/2 + (t : ℂ) * Complex.I)) := by
      funext t
      exact completedRiemannZeta_eq _
    rw [heq]
    exact (h0.sub h1).sub h2
  exact Complex.continuous_re.comp hz


theorem Xi_even (t : ℝ) : Xi (-t) = Xi t := by
  unfold Xi
  have h : (1/2 + ((-t : ℝ) : ℂ) * Complex.I) = 1 - (1/2 + (t : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, completedRiemannZeta_one_sub]


theorem Xi_zero_of_sign_change (a b : ℝ) (hab : a ≤ b)
    (h : (0 < Xi a ∧ Xi b < 0) ∨ (Xi a < 0 ∧ 0 < Xi b)) :
    ∃ t ∈ Set.Icc a b, riemannZeta (1/2 + (t : ℂ) * Complex.I) = 0 := by
  obtain ⟨t, ht, hXt⟩ : ∃ t ∈ Set.Icc a b, Xi t = 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨t, ht, hv⟩ := (intermediate_value_Icc' hab Xi_continuous.continuousOn)
        (show (0 : ℝ) ∈ Set.Icc (Xi b) (Xi a) from ⟨h2.le, h1.le⟩)
      exact ⟨t, ht, hv⟩
    · obtain ⟨t, ht, hv⟩ := (intermediate_value_Icc hab Xi_continuous.continuousOn)
        (show (0 : ℝ) ∈ Set.Icc (Xi a) (Xi b) from ⟨h1.le, h2.le⟩)
      exact ⟨t, ht, hv⟩
  refine ⟨t, ht, ?_⟩
  have hc : completedRiemannZeta (1/2 + (t : ℂ) * Complex.I) = 0 := by
    rw [Xi_ofReal_eq t, hXt, Complex.ofReal_zero]
  have hΓ : Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by rw [line_re]; norm_num)
  rw [riemannZeta_def_of_ne_zero (line_ne_zero t), hc, zero_div]


theorem Xi_zero_iff (t : ℝ) : Xi t = 0 ↔ riemannZeta (1/2 + (t : ℂ) * Complex.I) = 0 := by
  have hΓ : Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by rw [line_re]; norm_num)
  have hz : riemannZeta (1/2 + (t : ℂ) * Complex.I)
      = completedRiemannZeta (1/2 + (t : ℂ) * Complex.I) / Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I) :=
    riemannZeta_def_of_ne_zero (line_ne_zero t)
  rw [hz, div_eq_zero_iff, Xi_ofReal_eq t]
  simp only [Complex.ofReal_eq_zero, hΓ, or_false]

theorem Xi_zero_symm (t : ℝ) : Xi t = 0 ↔ Xi (-t) = 0 := by
  rw [Xi_even]

theorem zeta_zero_symm (t : ℝ) :
    riemannZeta (1/2 + (t : ℂ) * Complex.I) = 0 ↔ riemannZeta (1/2 + ((-t : ℝ) : ℂ) * Complex.I) = 0 := by
  rw [← Xi_zero_iff, ← Xi_zero_iff, Xi_even]

theorem Xi_zero_Ioo (a b : ℝ) (hab : a < b) (h : Xi a * Xi b < 0) :
    ∃ t ∈ Set.Ioo a b, Xi t = 0 := by
  have ha : Xi a ≠ 0 := fun e => by simp [e] at h
  have hb : Xi b ≠ 0 := fun e => by simp [e] at h
  obtain ⟨t, ht, hv⟩ : ∃ t ∈ Set.Icc a b, Xi t = 0 := by
    rcases lt_or_gt_of_ne ha with h1 | h1
    · have h2 : 0 < Xi b := by nlinarith
      exact intermediate_value_Icc hab.le Xi_continuous.continuousOn ⟨h1.le, h2.le⟩
    · have h2 : Xi b < 0 := by nlinarith
      exact intermediate_value_Icc' hab.le Xi_continuous.continuousOn ⟨h2.le, h1.le⟩
  refine ⟨t, ⟨?_, ?_⟩, hv⟩
  · exact lt_of_le_of_ne ht.1 (fun e => ha (e ▸ hv))
  · exact lt_of_le_of_ne ht.2 (fun e => hb (e ▸ hv))

theorem Xi_sign_changes_zeros (N : ℕ) (p : ℕ → ℝ) (hp : StrictMono p)
    (hs : ∀ i < N, Xi (p i) * Xi (p (i+1)) < 0) :
    ∃ S : Finset ℝ, S.card = N ∧ ∀ t ∈ S, riemannZeta (1/2 + (t : ℂ) * Complex.I) = 0 := by
  have key : ∀ i : ℕ, ∃ t : ℝ, i < N → (p i < t ∧ t < p (i+1) ∧ Xi t = 0) := by
    intro i
    by_cases hi : i < N
    · obtain ⟨t, ht, hx⟩ := Xi_zero_Ioo _ _ (hp (Nat.lt_succ_self i)) (hs i hi)
      exact ⟨t, fun _ => ⟨ht.1, ht.2, hx⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose t ht using key
  have hmono : StrictMonoOn t (Set.Iio N) := by
    apply strictMonoOn_of_lt_add_one (Set.ordConnected_Iio)
    intro i _ hi hj
    have h1 := ht i (Set.mem_Iio.mp hi) 
    have h2 := ht (i+1) (Set.mem_Iio.mp hj)
    exact lt_trans h1.2.1 h2.1
  refine ⟨(Finset.range N).image t, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    exact hmono.injOn (by simpa using hi) (by simpa using hj) e
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (Xi_zero_iff _).mp (ht i (Finset.mem_range.mp hi)).2.2


/-- Hardy's analytic input: Xi changes sign beyond every height. -/
def HardyInput : Prop := ∀ T : ℝ, ∃ a b : ℝ, T ≤ a ∧ a < b ∧ Xi a * Xi b < 0

theorem hardy_of_input (H : HardyInput) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨a, b, hTa, hab, hs⟩ := H (M + 1)
  obtain ⟨t, ht, hx⟩ := Xi_zero_Ioo a b hab hs
  have : t ≤ M := hM ((Xi_zero_iff t).mp hx)
  linarith [ht.1]

/-- Rung 1: failure of the input means Xi is one-signed on a tail. -/
theorem one_signed_of_not_input (h : ¬ HardyInput) :
    ∃ T : ℝ, (∀ t, T ≤ t → 0 ≤ Xi t) ∨ (∀ t, T ≤ t → Xi t ≤ 0) := by
  unfold HardyInput at h
  push_neg at h
  obtain ⟨T, hT⟩ := h
  by_cases hp : ∃ a, T ≤ a ∧ 0 < Xi a
  · obtain ⟨a, ha, hpa⟩ := hp
    refine ⟨T, Or.inl fun t ht => ?_⟩
    by_contra hneg
    push_neg at hneg
    rcases lt_trichotomy a t with h1 | h1 | h1
    · have := hT a t ha h1; nlinarith
    · subst h1; linarith
    · have := hT t a ht h1; nlinarith
  · push_neg at hp
    exact ⟨T, Or.inr hp⟩

/-- Contrapositive form: any analytic argument ruling out a one-signed tail gives Hardy. -/
theorem hardy_of_no_one_signed_tail
    (H : ∀ T : ℝ, ¬ ((∀ t, T ≤ t → 0 ≤ Xi t) ∨ (∀ t, T ≤ t → Xi t ≤ 0))) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} := by
  by_cases hI : HardyInput
  · exact hardy_of_input hI
  · obtain ⟨T, hT⟩ := one_signed_of_not_input hI
    exact absurd hT (H T)


noncomputable def gEnt (s : ℂ) : ℂ := s * (1 - s) * completedRiemannZeta₀ s - 1

theorem gEnt_diff : Differentiable ℂ gEnt := by
  unfold gEnt
  exact ((differentiable_id.mul ((differentiable_const _).sub differentiable_id)).mul
    differentiable_completedZeta₀).sub (differentiable_const _)

theorem gEnt_eq (s : ℂ) (h0 : s ≠ 0) (h1 : 1 - s ≠ 0) :
    gEnt s = s * (1 - s) * completedRiemannZeta s := by
  unfold gEnt
  rw [completedRiemannZeta_eq]
  field_simp
  ring

theorem Xi_not_zero_on (a b : ℝ) (hab : a < b) : ∃ t ∈ Set.Ioo a b, Xi t ≠ 0 := by
  by_contra h
  push_neg at h
  set c : ℝ := (a + b) / 2
  set z0 : ℂ := 1/2 + (c : ℂ) * Complex.I
  let u : ℝ → ℂ := fun x => 1/2 + ((c + x : ℝ) : ℂ) * Complex.I
  have hu : Continuous u := by fun_prop
  have hu0 : u 0 = z0 := by simp [u, z0]
  have hne : ∀ x : ℝ, x ≠ 0 → u x ≠ z0 := by
    intro x hx e
    have := congrArg Complex.im e
    simp [u, z0] at this
    exact hx this
  have htend : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin z0 {z0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := hu.tendsto 0
      rw [hu0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x hx => hne x (ne_of_gt hx))
  have hev : ∀ᶠ x in nhdsWithin (0:ℝ) (Set.Ioi 0), gEnt (u x) = 0 := by
    have hd : (0:ℝ) < (b - a) / 2 := by linarith
    filter_upwards [Ioo_mem_nhdsGT hd] with x hx
    have hx0 : Xi (c + x) = 0 := h _ ⟨by simp only [c]; linarith [hx.1], by simp only [c]; linarith [hx.2]⟩
    have hL : completedRiemannZeta (u x) = 0 := by
      show completedRiemannZeta (1/2 + ((c + x : ℝ) : ℂ) * Complex.I) = 0
      rw [Xi_ofReal_eq, hx0, Complex.ofReal_zero]
    rw [gEnt_eq _ (line_ne_zero _) (line_one_ne _), hL, mul_zero]
  have hfreq : ∃ᶠ z in nhdsWithin z0 {z0}ᶜ, gEnt z = 0 := htend.frequently hev.frequently
  have hall := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun z _ => gEnt_diff.analyticAt z) isPreconnected_univ (Set.mem_univ z0) hfreq
  have := hall (Set.mem_univ (0:ℂ))
  simp [gEnt] at this

/-- Xi is not identically zero on any tail. -/
theorem Xi_tail_nonzero (T : ℝ) : ∃ t, T < t ∧ Xi t ≠ 0 := by
  obtain ⟨t, ht, h⟩ := Xi_not_zero_on T (T + 1) (by linarith)
  exact ⟨t, ht.1, h⟩


open MeasureTheory Set

theorem moment_family_pos {ι : Type*} (g : ι → ℝ → ℝ) (T s t0 K c0 : ℝ) (hT : 0 ≤ T)
    (hsT : T < s) (hst : s < t0) (hc0 : 0 < c0) (hK0 : 0 ≤ K)
    (hK : ∀ i, ∀ t ∈ Icc 0 T, ‖g i t‖ ≤ K) (hpos : ∀ i t, T ≤ t → 0 ≤ g i t)
    (hlow : ∀ i, ∀ t ∈ Icc s t0, c0 ≤ g i t)
    (hint : ∀ n : ℕ, ∀ i, IntegrableOn (fun t => t^(2*n) * g i t) (Ioi 0)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i, 0 < ∫ t in Ioi 0, t^(2*n) * g i t := by
  set c := c0 * (t0 - s) with hc
  have hc0' : 0 < c := mul_pos hc0 (by linarith)
  have key : ∀ n : ℕ, ∀ i, s^(2*n) * c - T^(2*n) * (K * T) ≤ ∫ t in Ioi 0, t^(2*n) * g i t := by
    intro n i
    have hsplit : ∫ t in Ioi 0, t^(2*n) * g i t
        = (∫ t in Ioc 0 T, t^(2*n) * g i t) + ∫ t in Ioi T, t^(2*n) * g i t := by
      rw [← Ioc_union_Ioi_eq_Ioi hT]
      exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((hint n i).mono_set Ioc_subset_Ioi_self) ((hint n i).mono_set (Ioi_subset_Ioi hT))
    have h1 : -(T^(2*n) * (K * T)) ≤ ∫ t in Ioc 0 T, t^(2*n) * g i t := by
      have hb : ‖∫ t in Ioc 0 T, t^(2*n) * g i t‖ ≤ T^(2*n) * K * (volume (Ioc 0 T)).toReal := by
        apply norm_setIntegral_le_of_norm_le_const (by simp)
        intro t ht
        rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos ht.1]
        exact mul_le_mul (pow_le_pow_left₀ ht.1.le ht.2 _) (hK i t ⟨ht.1.le, ht.2⟩)
          (norm_nonneg _) (by positivity)
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), sub_zero] at hb
      have := neg_abs_le (∫ t in Ioc 0 T, t^(2*n) * g i t)
      rw [← Real.norm_eq_abs] at this
      nlinarith
    have h2 : s^(2*n) * c ≤ ∫ t in Ioi T, t^(2*n) * g i t := by
      have hsub : Icc s t0 ⊆ Ioi T := fun t ht => lt_of_lt_of_le hsT ht.1
      have hm : ∫ t in Icc s t0, t^(2*n) * g i t ≤ ∫ t in Ioi T, t^(2*n) * g i t := by
        apply setIntegral_mono_set ((hint n i).mono_set (Ioi_subset_Ioi hT))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (pow_nonneg (hT.trans ht.le) _) (hpos i t ht.le)
        · exact Filter.Eventually.of_forall hsub
      have hl : ∫ t in Icc s t0, s^(2*n) * c0 ≤ ∫ t in Icc s t0, t^(2*n) * g i t := by
        apply setIntegral_mono_on (continuous_const.integrableOn_Icc) ((hint n i).mono_set
          (fun t ht => lt_of_le_of_lt hT (lt_of_lt_of_le hsT ht.1))) measurableSet_Icc
        intro t ht
        have hs0 : 0 ≤ s := by linarith
        exact mul_le_mul (pow_le_pow_left₀ hs0 ht.1 _) (hlow i t ht) hc0.le
          (pow_nonneg (by linarith [ht.1]) _)
      have hv : ∫ t in Icc s t0, s^(2*n) * c0 = s^(2*n) * c := by
        rw [setIntegral_const, smul_eq_mul]
        have hvol : volume.real (Icc s t0) = t0 - s := by
          rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        rw [hvol, hc]; ring
      linarith
    rw [hsplit]; linarith
  have hs0 : 0 < s := by linarith
  have hr : Filter.Tendsto (fun n : ℕ => (T/s)^(2*n)) Filter.atTop (nhds 0) := by
    have h0 : 0 ≤ (T/s)^2 := by positivity
    have h1 : (T/s)^2 < 1 := by
      have : T/s < 1 := (div_lt_one hs0).mpr hsT
      have : 0 ≤ T/s := by positivity
      nlinarith
    have := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
    simpa [pow_mul] using this
  have hev := (hr.eventually (gt_mem_nhds (show (0:ℝ) < c / (K * T + 1) by positivity)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn i => ?_⟩
  have h := hN n hn
  have hk := key n i
  have hsn : 0 < s^(2*n) := by positivity
  rw [div_pow, div_lt_div_iff₀ hsn (by positivity)] at h
  nlinarith [mul_nonneg hK0 hT, pow_nonneg hT (2*n)]

/-- Hardy weight: (t^2+1/4) cosh(α t), turning Λ on the line into Ξ-type moments. -/
noncomputable def hw (α t : ℝ) : ℝ := (t^2 + 1/4) * Real.cosh (α * t)

theorem tail_moments_pos (f : ℝ → ℝ) (hf : Continuous f)
    (hnz : ∀ T, ∃ t, T < t ∧ f t ≠ 0) (T : ℝ) (hpos0 : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : ∀ n : ℕ, ∀ α ∈ Ico 0 (Real.pi/4),
      IntegrableOn (fun t => t^(2*n) * (hw α t * f t)) (Ioi 0)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ α ∈ Ico 0 (Real.pi/4), 0 < ∫ t in Ioi 0, t^(2*n) * (hw α t * f t) := by
  set T' := max T 0 with hT'
  have hT'0 : 0 ≤ T' := le_max_right _ _
  have hpos : ∀ t, T' ≤ t → 0 ≤ f t := fun t ht => hpos0 t ((le_max_left _ _).trans ht)
  obtain ⟨t0, ht0, hft0⟩ := hnz T'
  have hf0 : 0 < f t0 := lt_of_le_of_ne (hpos t0 ht0.le) (Ne.symm hft0)
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ > 0, ∀ t, |t - t0| < δ → f t0 / 2 < f t := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hf t0 (f t0 / 2) (by linarith)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have := h t (by rwa [Real.dist_eq])
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  set s := max (t0 - δ/2) ((T' + t0)/2) with hs
  have hsT : T' < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hst : s < t0 := max_lt (by linarith) (by linarith)
  obtain ⟨K0, hK0⟩ : ∃ K, ∀ t ∈ Icc 0 T', ‖f t‖ ≤ K :=
    isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hK00 : 0 ≤ K0 := (norm_nonneg _).trans (hK0 0 ⟨le_rfl, hT'0⟩)
  have hpi : Real.pi / 4 ≤ 1 := by linarith [Real.pi_le_four]
  have := moment_family_pos (ι := {α : ℝ // α ∈ Ico 0 (Real.pi/4)})
    (fun i t => hw i.1 t * f t) T' s t0
    ((T'^2 + 1/4) * Real.cosh T' * K0) (1/4 * (f t0 / 2)) hT'0 hsT hst (by positivity)
    (by have := Real.cosh_pos T'; positivity)
    (by
      intro i t ht
      rw [norm_mul, hw, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity), abs_of_pos (Real.cosh_pos _)]
      have h1 : t^2 + 1/4 ≤ T'^2 + 1/4 := by nlinarith [ht.1, ht.2]
      have h2 : Real.cosh (i.1 * t) ≤ Real.cosh T' := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg i.2.1 ht.1), abs_of_nonneg hT'0]
        nlinarith [i.2.1, i.2.2, ht.1, ht.2]
      exact mul_le_mul (mul_le_mul h1 h2 (Real.cosh_pos _).le (by positivity)) (hK0 t ht)
        (norm_nonneg _) (by have := Real.cosh_pos T'; positivity))
    (by
      intro i t ht
      exact mul_nonneg (mul_nonneg (by positivity) (Real.cosh_pos _).le) (hpos t ht))
    (by
      intro i t ht
      have hft : f t0 / 2 < f t := hδf t (by
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, le_max_left (t0 - δ/2) ((T' + t0)/2)])
      have h1 : (1:ℝ)/4 ≤ t^2 + 1/4 := by nlinarith
      have h2 : (1:ℝ) ≤ Real.cosh (i.1 * t) := Real.one_le_cosh _
      show 1/4 * (f t0 / 2) ≤ hw i.1 t * f t
      unfold hw
      have : 1/4 * 1 ≤ (t^2 + 1/4) * Real.cosh (i.1 * t) :=
        mul_le_mul h1 h2 (by norm_num) (by positivity)
      nlinarith)
    (fun n i => hint n i.1 i.2)
  obtain ⟨N, hN⟩ := this
  exact ⟨N, fun n hn α hα => hN n hn ⟨α, hα⟩⟩

/-- The named analytic input, narrowed to Hardy's moment statement. -/
def HardyMomentInput : Prop :=
  (∀ n : ℕ, ∀ α ∈ Ico 0 (Real.pi/4),
      IntegrableOn (fun t => t^(2*n) * (hw α t * Xi t)) (Ioi 0)) ∧
  ∀ N : ℕ, (∃ n ≥ N, ∃ α ∈ Ico 0 (Real.pi/4), ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t) < 0) ∧
           (∃ n ≥ N, ∃ α ∈ Ico 0 (Real.pi/4), 0 < ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t))

theorem hardy_of_moment_input (H : HardyMomentInput) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} := by
  apply hardy_of_no_one_signed_tail
  intro T hT
  obtain ⟨hint, hsign⟩ := H
  rcases hT with hp | hn
  · obtain ⟨N, hN⟩ := tail_moments_pos Xi Xi_continuous Xi_tail_nonzero T hp hint
    obtain ⟨n, hn, α, hα, hlt⟩ := (hsign N).1
    linarith [hN n hn α hα]
  · have hint' : ∀ n : ℕ, ∀ α ∈ Ico 0 (Real.pi/4),
        IntegrableOn (fun t => t^(2*n) * (hw α t * (-Xi t))) (Ioi 0) := by
      intro n α hα
      have := (hint n α hα).neg
      refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp only [Pi.neg_apply]; ring
    have hnz : ∀ T, ∃ t, T < t ∧ -Xi t ≠ 0 := fun T => by
      obtain ⟨t, ht, h⟩ := Xi_tail_nonzero T
      exact ⟨t, ht, neg_ne_zero.mpr h⟩
    obtain ⟨N, hN⟩ := tail_moments_pos (fun t => -Xi t) Xi_continuous.neg hnz T
      (fun t ht => neg_nonneg.mpr (hn t ht)) hint'
    obtain ⟨n, hn', α, hα, hgt⟩ := (hsign N).2
    have h := hN n hn' α hα
    have e : ∫ t in Ioi 0, t^(2*n) * (hw α t * (-Xi t))
        = -∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t) := by
      rw [← integral_neg]; congr 1; funext t; ring
    linarith


/-- Decay input on the critical line (true: Stirling + convexity bound for ζ). -/
def XiDecay : Prop := ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |Xi t| ≤ C * (1 + t) * Real.exp (-(Real.pi/4) * t)

theorem cosh_le_exp_of_nonneg (x : ℝ) (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem one_add_pow_le (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : ℕ) :
    (1 + t)^k ≤ (δ⁻¹)^k * Real.exp (k * δ * t) := by
  have h1 : 1 + t ≤ δ⁻¹ * Real.exp (δ * t) := by
    have he : 1 + δ * t ≤ Real.exp (δ * t) := by linarith [Real.add_one_le_exp (δ * t)]
    rw [le_inv_mul_iff₀ hδ]
    nlinarith
  calc (1 + t)^k ≤ (δ⁻¹ * Real.exp (δ * t))^k := pow_le_pow_left₀ (by linarith) h1 k
    _ = (δ⁻¹)^k * Real.exp (k * δ * t) := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

theorem moments_integrable_of_decay (hD : XiDecay) :
    ∀ n : ℕ, ∀ α ∈ Ico 0 (Real.pi/4),
      IntegrableOn (fun t => t^(2*n) * (hw α t * Xi t)) (Ioi 0) := by
  obtain ⟨C, hC⟩ := hD
  intro n α hα
  have hC0 : 0 ≤ C := by
    have := hC 0 le_rfl
    simp at this
    linarith [abs_nonneg (Xi 0)]
  set ε := Real.pi/4 - α with hε
  have hε0 : 0 < ε := by linarith [hα.2]
  have hε1 : ε ≤ 1 := by linarith [Real.pi_le_four, hα.1]
  set k : ℕ := 2*n + 3 with hk
  have hk0 : (0:ℝ) < k := by positivity
  have hk3 : (3:ℝ) ≤ k := by simp only [hk]; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  set δ := ε / (2 * k) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]; linarith
  have hkδ : (k:ℝ) * δ = ε / 2 := by rw [hδ]; field_simp
  have hG : IntegrableOn (fun t => C * (δ⁻¹)^k * Real.exp (-(ε/2) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by linarith)).const_mul _
  have hcont : Continuous (fun t => t^(2*n) * (hw α t * Xi t)) := by
    unfold hw; exact (continuous_pow _).mul ((by fun_prop : Continuous fun t : ℝ =>
      (t^2 + 1/4) * Real.cosh (α * t)).mul Xi_continuous)
  refine hG.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht0, hw, abs_of_pos (by have := Real.cosh_pos (α * t); positivity)]
  have hcosh : Real.cosh (α * t) ≤ Real.exp (α * t) :=
    cosh_le_exp_of_nonneg _ (mul_nonneg hα.1 ht0)
  have hX := hC t ht0
  have hexp : Real.exp (α * t) * Real.exp (-(Real.pi/4) * t) = Real.exp (-ε * t) := by
    rw [← Real.exp_add]; congr 1; rw [hε]; ring
  have hexp2 : Real.exp (k * δ * t) * Real.exp (-ε * t) = Real.exp (-(ε/2) * t) := by
    rw [← Real.exp_add, hkδ]; congr 1; ring
  have hpow := one_add_pow_le t δ ht0 hδ0 hδ1 k
  calc t^(2*n) * ((t^2 + 1/4) * Real.cosh (α * t) * |Xi t|)
      ≤ (1+t)^(2*n) * ((1+t)^2 * Real.exp (α * t) * (C * (1 + t) * Real.exp (-(Real.pi/4) * t))) := by
        gcongr
        · linarith
        · nlinarith
    _ = C * (1+t)^k * (Real.exp (α * t) * Real.exp (-(Real.pi/4) * t)) := by rw [hk]; ring
    _ = C * (1+t)^k * Real.exp (-ε * t) := by rw [hexp]
    _ ≤ C * ((δ⁻¹)^k * Real.exp (k * δ * t)) * Real.exp (-ε * t) := by gcongr
    _ = C * (δ⁻¹)^k * (Real.exp (k * δ * t) * Real.exp (-ε * t)) := by ring
    _ = C * (δ⁻¹)^k * Real.exp (-(ε/2) * t) := by rw [hexp2]

/-- Sign-alternation input (Hardy's theta-boundary computation). -/
def HardySignInput : Prop :=
  ∀ N : ℕ, (∃ n ≥ N, ∃ α ∈ Ico 0 (Real.pi/4), ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t) < 0) ∧
           (∃ n ≥ N, ∃ α ∈ Ico 0 (Real.pi/4), 0 < ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t))

theorem hardy_of_decay_and_sign (hD : XiDecay) (hS : HardySignInput) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} :=
  hardy_of_moment_input ⟨moments_integrable_of_decay hD, hS⟩

#print axioms cosh_le_exp_of_nonneg
#print axioms one_add_pow_le
#print axioms moments_integrable_of_decay
#print axioms hardy_of_decay_and_sign
