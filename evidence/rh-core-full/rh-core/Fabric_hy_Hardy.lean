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


theorem zeta_line_bound (t : ℝ) :
    ‖riemannZeta (1/2 + (t : ℂ) * Complex.I)‖ ≤ 4 * (1 + |t|) := by
  set s : ℂ := 1/2 + (t : ℂ) * Complex.I with hs
  have h0 : 0 < s.re := by rw [hs, line_re]; norm_num
  have h1 : s ≠ 1 := fun e => line_one_ne t (sub_eq_zero.mpr e.symm)
  have hem := zeta_euler_maclaurin 1 le_rfl s h0 h1
  have htail : (∑' k : ℕ, emD (((1:ℕ):ℝ) + k) s) = emTail 1 s := rfl
  rw [htail] at hem
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Complex.one_cpow, Nat.cast_one,
    div_one] at hem
  have hT := emTail_bound 1 le_rfl s h0 h1
  have hre : s.re = 1/2 := by rw [hs, line_re]
  rw [hre, Nat.cast_one, Real.one_rpow] at hT
  have hsn : ‖s‖ ≤ 1/2 + |t| := by
    rw [hs]
    calc ‖(1/2 : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(1/2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1/2 + |t| := by simp [Complex.norm_real]
  have hs1 : (1:ℝ)/2 ≤ ‖s - 1‖ := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, hre, Complex.one_re] at this
    norm_num at this ⊢
    linarith
  have hinv : ‖1 / (s - 1)‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
    linarith
  rw [hem]
  calc ‖1 + 1 / (s - 1) - emTail 1 s‖ ≤ ‖(1:ℂ) + 1 / (s - 1)‖ + ‖emTail 1 s‖ := norm_sub_le _ _
    _ ≤ (‖(1:ℂ)‖ + ‖1 / (s - 1)‖) + ‖emTail 1 s‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (1 + 2) + ‖s‖ * 1 / (1/2) := by rw [norm_one]; gcongr
    _ ≤ 4 * (1 + |t|) := by
      have : ‖s‖ * 1 / (1/2) = 2 * ‖s‖ := by ring
      rw [this]; nlinarith [abs_nonneg t]

/-- Gamma-factor decay on the critical line (Stirling; not in Mathlib). -/
def GammaRDecay : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I)‖ ≤ C * Real.exp (-(Real.pi/4) * t)

theorem xiDecay_of_gamma (hG : GammaRDecay) : XiDecay := by
  obtain ⟨C, hC⟩ := hG
  refine ⟨4 * C, fun t ht => ?_⟩
  set s : ℂ := 1/2 + (t : ℂ) * Complex.I with hs
  have hΓ : Complex.Gammaℝ s ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hs, line_re]; norm_num)
  have hz : riemannZeta s = completedRiemannZeta s / Complex.Gammaℝ s :=
    riemannZeta_def_of_ne_zero (line_ne_zero t)
  have hL : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [hz, div_mul_cancel₀ _ hΓ]
  have hX : |Xi t| = ‖riemannZeta s‖ * ‖Complex.Gammaℝ s‖ := by
    rw [← norm_mul, ← hL, hs, Xi_ofReal_eq, Complex.norm_real, Real.norm_eq_abs]
  rw [hX]
  have hzb := zeta_line_bound t
  rw [abs_of_nonneg ht] at hzb
  calc ‖riemannZeta s‖ * ‖Complex.Gammaℝ s‖ ≤ (4 * (1 + t)) * (C * Real.exp (-(Real.pi/4) * t)) :=
        mul_le_mul hzb (hC t ht) (norm_nonneg _) (by linarith)
    _ = 4 * C * (1 + t) * Real.exp (-(Real.pi/4) * t) := by ring

theorem hardy_of_gamma_decay_and_sign (hG : GammaRDecay) (hS : HardySignInput) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} :=
  hardy_of_decay_and_sign (xiDecay_of_gamma hG) hS


theorem norm_sin_ge_sinh (a b : ℝ) (hb : 0 ≤ b) :
    Real.sinh b ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
  have he : Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)
      = ((Real.sin a * Real.cosh b : ℝ) : ℂ) + ((Real.cos a * Real.sinh b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sin_add_mul_I]
    push_cast
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have hn : ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2
      = (Real.sin a * Real.cosh b)^2 + (Real.cos a * Real.sinh b)^2 := by
    rw [he, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hs0 : 0 ≤ Real.sinh b := Real.sinh_nonneg_iff.mpr hb
  have hc : Real.cosh b ^ 2 = Real.sinh b ^ 2 + 1 := Real.cosh_sq b
  have hsc : Real.sin a ^ 2 + Real.cos a ^ 2 = 1 := Real.sin_sq_add_cos_sq a
  have hsq : Real.sinh b ^ 2 ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 := by
    rw [hn]
    nlinarith [sq_nonneg (Real.sin a)]
  exact (pow_le_pow_iff_left₀ hs0 (norm_nonneg _) two_ne_zero).mp hsq

theorem gamma_quarter_product (y : ℝ) (hy : 0 < y) :
    ‖Complex.Gamma (1/4 + (y : ℂ) * Complex.I)‖ * ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖
      ≤ Real.pi / Real.sinh (Real.pi * y) := by
  set z : ℂ := 1/4 + (y : ℂ) * Complex.I with hz
  have hconj : ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖ = ‖Complex.Gamma (1 - z)‖ := by
    have : (1 - z) = (starRingEnd ℂ) (3/4 + (y : ℂ) * Complex.I) := by
      rw [hz]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_ofNat, map_one]
      ring
    rw [this, Complex.Gamma_conj, Complex.norm_conj]
  rw [hconj, ← norm_mul, Complex.Gamma_mul_Gamma_one_sub, norm_div]
  have hpz : (Real.pi : ℂ) * z = ((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    rw [hz]; push_cast; ring
  rw [hpz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hsp : 0 < Real.sinh (Real.pi * y) := Real.sinh_pos_iff.mpr (by positivity)
  exact div_le_div_of_nonneg_left Real.pi_pos.le hsp (norm_sin_ge_sinh _ _ (by positivity))


theorem gamma_quarter_ratio : ∃ K : ℝ, ∀ y : ℝ,
    ‖Complex.Gamma (1/4 + (y : ℂ) * Complex.I)‖ ≤ K * ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖ := by
  set I0 : ℝ := ∫ x in (0:ℝ)..1, ‖(x : ℂ) ^ ((1/4 : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1/2 : ℂ) - 1)‖
  have hG2 : Complex.Gamma (1/2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hG2n : 0 < ‖Complex.Gamma (1/2)‖ := norm_pos_iff.mpr hG2
  refine ⟨I0 / ‖Complex.Gamma (1/2)‖, fun y => ?_⟩
  set s : ℂ := 1/4 + (y : ℂ) * Complex.I with hs
  have hsre : 0 < s.re := by rw [hs]; simp
  have hβ := Complex.Gamma_mul_Gamma_eq_betaIntegral hsre (show 0 < (1/2 : ℂ).re by norm_num)
  have hsum : s + 1/2 = 3/4 + (y : ℂ) * Complex.I := by rw [hs]; ring
  rw [hsum] at hβ
  have hB : ‖Complex.betaIntegral s (1/2)‖ ≤ I0 := by
    unfold Complex.betaIntegral
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only
    rw [norm_mul, norm_mul]
    congr 1
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · subst h0
      have h1 : s - 1 ≠ 0 := by
        intro e; have := congrArg Complex.re e; rw [hs] at this; simp at this; norm_num at this
      have h2 : (1/4 : ℂ) - 1 ≠ 0 := by norm_num
      rw [Complex.ofReal_zero, Complex.zero_cpow h1, Complex.zero_cpow h2]
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos h0, Complex.norm_cpow_eq_rpow_re_of_pos h0]
      congr 1
      rw [hs]; simp
  have hmain : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1/2)‖
      ≤ ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖ * I0 := by
    rw [← norm_mul, hβ, norm_mul]
    exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hG2n]
  linarith [mul_comm I0 ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖]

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


theorem sinh_ge_exp_div_four (x : ℝ) (hx : 1 ≤ x) : Real.exp x / 4 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h2 : 2 ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith
  have hpos := Real.exp_pos (-x)
  nlinarith

theorem gamma_quarter_decay : ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
    ‖Complex.Gamma (1/4 + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-(Real.pi/2) * y) := by
  obtain ⟨K, hK⟩ := gamma_quarter_ratio
  have hKpos : 0 ≤ K := by
    have h := hK 0
    have hb : 0 < ‖Complex.Gamma (3/4 + ((0:ℝ) : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
    by_contra hneg
    push_neg at hneg
    have : K * ‖Complex.Gamma (3/4 + ((0:ℝ) : ℂ) * Complex.I)‖ < 0 := mul_neg_of_neg_of_pos hneg hb
    linarith [norm_nonneg (Complex.Gamma (1/4 + ((0:ℝ) : ℂ) * Complex.I))]
  refine ⟨Real.sqrt (4 * K * Real.pi), fun y hy => ?_⟩
  set a := ‖Complex.Gamma (1/4 + (y : ℂ) * Complex.I)‖
  set b := ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hab := gamma_quarter_product y (by linarith)
  have hpy : 1 ≤ Real.pi * y := by nlinarith [Real.pi_gt_three]
  have hsh := sinh_ge_exp_div_four _ hpy
  have hepos := Real.exp_pos (Real.pi * y)
  have hsp : 0 < Real.sinh (Real.pi * y) := by linarith
  have hab2 : a * b ≤ 4 * Real.pi * Real.exp (-(Real.pi * y)) := by
    refine hab.trans ?_
    rw [div_le_iff₀ hsp]
    have : Real.exp (-(Real.pi * y)) * Real.exp (Real.pi * y) = 1 := by rw [← Real.exp_add]; simp
    have hm := mul_le_mul_of_nonneg_left hsh
      (show 0 ≤ 4 * Real.pi * Real.exp (-(Real.pi * y)) by positivity)
    have : 4 * Real.pi * Real.exp (-(Real.pi * y)) * (Real.exp (Real.pi * y) / 4) = Real.pi := by
      rw [show 4 * Real.pi * Real.exp (-(Real.pi * y)) * (Real.exp (Real.pi * y) / 4)
        = Real.pi * (Real.exp (-(Real.pi * y)) * Real.exp (Real.pi * y)) by ring, this, mul_one]
    linarith
  have hsq : a ^ 2 ≤ (Real.sqrt (4 * K * Real.pi) * Real.exp (-(Real.pi/2) * y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    have he : ((2:ℕ):ℝ) * (-(Real.pi/2) * y) = -(Real.pi * y) := by push_cast; ring
    rw [he]
    have h1 : a * a ≤ a * (K * b) := mul_le_mul_of_nonneg_left (hK y) ha
    have h2 : K * (a * b) ≤ K * (4 * Real.pi * Real.exp (-(Real.pi * y))) :=
      mul_le_mul_of_nonneg_left hab2 hKpos
    nlinarith
  exact (pow_le_pow_iff_left₀ ha (by positivity) two_ne_zero).mp hsq

theorem gammaR_line_decay : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    ‖Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I)‖ ≤ C * Real.exp (-(Real.pi/4) * t) := by
  obtain ⟨C1, hC1⟩ := gamma_quarter_decay
  have hcont : ContinuousOn (fun t : ℝ => Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I)) (Set.Icc 0 2) :=
    fun t _ => (ContinuousAt.comp (g := Complex.Gammaℝ)
      (gammaR_diffAt (by simp)).continuousAt (by fun_prop)).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C1 (M * Real.exp (Real.pi/2)), fun t ht => ?_⟩
  rcases le_or_gt t 2 with h2 | h2
  · have hb := hM t ⟨ht, h2⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hb
    have he : Real.exp (-(Real.pi/2)) ≤ Real.exp (-(Real.pi/4) * t) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hee : Real.exp (Real.pi/2) * Real.exp (-(Real.pi/2)) = 1 := by rw [← Real.exp_add]; simp
    calc ‖Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I)‖ ≤ M := hb
      _ = M * Real.exp (Real.pi/2) * Real.exp (-(Real.pi/2)) := by rw [mul_assoc, hee, mul_one]
      _ ≤ M * Real.exp (Real.pi/2) * Real.exp (-(Real.pi/4) * t) := by gcongr
      _ ≤ max C1 (M * Real.exp (Real.pi/2)) * Real.exp (-(Real.pi/4) * t) := by
        gcongr; exact le_max_right _ _
  · have hy : (1:ℝ) ≤ t / 2 := by linarith
    have hg := hC1 (t/2) hy
    rw [Complex.Gammaℝ_def]
    have hhalf : (1/2 + (t : ℂ) * Complex.I) / 2 = 1/4 + ((t/2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hhalf, norm_mul]
    have hp : ‖(Real.pi : ℂ) ^ (-(1/2 + (t : ℂ) * Complex.I) / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      simp; norm_num
    have he : Real.exp (-(Real.pi/2) * (t/2)) = Real.exp (-(Real.pi/4) * t) := by congr 1; ring
    rw [he] at hg
    have hC10 : 0 ≤ C1 * Real.exp (-(Real.pi/4) * t) := (norm_nonneg _).trans hg
    calc ‖(Real.pi : ℂ) ^ (-(1/2 + (t : ℂ) * Complex.I) / 2)‖ * ‖Complex.Gamma (1/4 + ((t/2 : ℝ) : ℂ) * Complex.I)‖
        ≤ 1 * (C1 * Real.exp (-(Real.pi/4) * t)) := mul_le_mul hp hg (norm_nonneg _) zero_le_one
      _ = C1 * Real.exp (-(Real.pi/4) * t) := one_mul _
      _ ≤ max C1 (M * Real.exp (Real.pi/2)) * Real.exp (-(Real.pi/4) * t) := by
        gcongr; exact le_max_left _ _


theorem gammaRDecay_holds : GammaRDecay := gammaR_line_decay

theorem xiDecay_holds : XiDecay := xiDecay_of_gamma gammaRDecay_holds

theorem hardy_of_sign (hS : HardySignInput) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} :=
  hardy_of_decay_and_sign xiDecay_holds hS


/-- Hardy's boundary limit (1914): with M n α = ∫ t^(2n) (t^2+1/4) cosh(α t) Λ(1/2+it) dt
    = -2 ∫ t^(2n) cosh(α t) Ξ(t) dt, the limit as α → π/4⁻ is (-1)^(n+1) c_n with c_n > 0. -/
def HardyLimitInput : Prop :=
  ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto (fun α => ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t))
      (nhdsWithin (Real.pi/4) (Iio (Real.pi/4))) (nhds ((-1)^(n+1) * c))

theorem exists_alpha_of_limit (n : ℕ) (L : ℝ)
    (h : Filter.Tendsto (fun α => ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t))
      (nhdsWithin (Real.pi/4) (Iio (Real.pi/4))) (nhds L)) :
    (L < 0 → ∃ α ∈ Ico 0 (Real.pi/4), ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t) < 0) ∧
    (0 < L → ∃ α ∈ Ico 0 (Real.pi/4), 0 < ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t)) := by
  have hI : Ioo 0 (Real.pi/4) ∈ nhdsWithin (Real.pi/4) (Iio (Real.pi/4)) :=
    Ioo_mem_nhdsLT (by positivity)
  constructor
  · intro hL
    obtain ⟨α, h1, h2⟩ := ((h.eventually (gt_mem_nhds hL)).and hI).exists
    exact ⟨α, ⟨h2.1.le, h2.2⟩, h1⟩
  · intro hL
    obtain ⟨α, h1, h2⟩ := ((h.eventually (lt_mem_nhds hL)).and hI).exists
    exact ⟨α, ⟨h2.1.le, h2.2⟩, h1⟩

theorem sign_of_limit (H : HardyLimitInput) : HardySignInput := by
  intro N
  constructor
  · obtain ⟨c, hc, hl⟩ := H (2*N)
    have hneg : (-1:ℝ)^(2*N+1) * c < 0 := by
      rw [pow_succ, pow_mul]; norm_num; exact hc
    obtain ⟨α, hα, h⟩ := (exists_alpha_of_limit _ _ hl).1 hneg
    exact ⟨2*N, by omega, α, hα, h⟩
  · obtain ⟨c, hc, hl⟩ := H (2*N+1)
    have hpos : 0 < (-1:ℝ)^(2*N+1+1) * c := by
      rw [show 2*N+1+1 = 2*(N+1) by ring, pow_mul]; norm_num; exact hc
    obtain ⟨α, hα, h⟩ := (exists_alpha_of_limit _ _ hl).2 hpos
    exact ⟨2*N+1, by omega, α, hα, h⟩

theorem hardy_of_limit (H : HardyLimitInput) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} :=
  hardy_of_sign (sign_of_limit H)



/-! ## Corrected Hardy route: PLAIN cosh weight (Hardy-Titchmarsh 2.16 uses Ξ/(t²+1/4) = -Λ/2). -/

theorem hyc_tail_moments_pos (f : ℝ → ℝ) (hf : Continuous f)
    (hnz : ∀ T, ∃ t, T < t ∧ f t ≠ 0) (T : ℝ) (hpos0 : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : ∀ n : ℕ, ∀ α ∈ Ico 0 (Real.pi/4),
      IntegrableOn (fun t => t^(2*n) * (Real.cosh (α * t) * f t)) (Ioi 0)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ α ∈ Ico 0 (Real.pi/4), 0 < ∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * f t) := by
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
    (fun i t => Real.cosh (i.1 * t) * f t) T' s t0
    (Real.cosh T' * K0) (f t0 / 2) hT'0 hsT hst (by positivity)
    (by have := Real.cosh_pos T'; positivity)
    (by
      intro i t ht
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
      have h2 : Real.cosh (i.1 * t) ≤ Real.cosh T' := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg i.2.1 ht.1), abs_of_nonneg hT'0]
        nlinarith [i.2.1, i.2.2, ht.1, ht.2]
      exact mul_le_mul h2 (hK0 t ht) (norm_nonneg _) (Real.cosh_pos _).le)
    (by
      intro i t ht
      exact mul_nonneg (Real.cosh_pos _).le (hpos t ht))
    (by
      intro i t ht
      have hft : f t0 / 2 < f t := hδf t (by
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, le_max_left (t0 - δ/2) ((T' + t0)/2)])
      have h2 : (1:ℝ) ≤ Real.cosh (i.1 * t) := Real.one_le_cosh _
      show f t0 / 2 ≤ Real.cosh (i.1 * t) * f t
      nlinarith)
    (fun n i => hint n i.1 i.2)
  obtain ⟨N, hN⟩ := this
  exact ⟨N, fun n hn α hα => hN n hn ⟨α, hα⟩⟩

theorem hyc_moments_integrable :
    ∀ n : ℕ, ∀ α ∈ Ico 0 (Real.pi/4),
      IntegrableOn (fun t => t^(2*n) * (Real.cosh (α * t) * Xi t)) (Ioi 0) := by
  intro n α hα
  have h := moments_integrable_of_decay xiDecay_holds n α hα
  have hcont : Continuous (fun t => t^(2*n) * (Real.cosh (α * t) * Xi t)) := by
    exact (continuous_pow _).mul ((by fun_prop : Continuous fun t : ℝ =>
      Real.cosh (α * t)).mul Xi_continuous)
  refine (h.norm.const_mul 4).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hc : 0 < Real.cosh (α * t) := Real.cosh_pos _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, hw, abs_mul,
    abs_of_pos hc, abs_of_pos (show (0:ℝ) < t^2 + 1/4 by positivity)]
  have hq : (1:ℝ) ≤ 4 * (t^2 + 1/4) := by nlinarith
  have hA := mul_nonneg (abs_nonneg (t^(2*n))) (abs_nonneg (Xi t))
  nlinarith [mul_nonneg hA hc.le]

/-- CORRECTED analytic input (Hardy 1914 / Titchmarsh 2.16): plain cosh moments of Ξ-on-the-line.
    Numerically the limit is (-1)^(n+1) * 2π cos(π/8) / 4^n. -/
def HardyLimitInputC : Prop :=
  ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto (fun α => ∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t))
      (nhdsWithin (Real.pi/4) (Iio (Real.pi/4))) (nhds ((-1)^(n+1) * c))

theorem hyc_exists_alpha (n : ℕ) (L : ℝ)
    (h : Filter.Tendsto (fun α => ∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t))
      (nhdsWithin (Real.pi/4) (Iio (Real.pi/4))) (nhds L)) :
    (L < 0 → ∃ α ∈ Ico 0 (Real.pi/4), ∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t) < 0) ∧
    (0 < L → ∃ α ∈ Ico 0 (Real.pi/4), 0 < ∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t)) := by
  have hI : Ioo 0 (Real.pi/4) ∈ nhdsWithin (Real.pi/4) (Iio (Real.pi/4)) :=
    Ioo_mem_nhdsLT (by positivity)
  constructor
  · intro hL
    obtain ⟨α, h1, h2⟩ := ((h.eventually (gt_mem_nhds hL)).and hI).exists
    exact ⟨α, ⟨h2.1.le, h2.2⟩, h1⟩
  · intro hL
    obtain ⟨α, h1, h2⟩ := ((h.eventually (lt_mem_nhds hL)).and hI).exists
    exact ⟨α, ⟨h2.1.le, h2.2⟩, h1⟩

theorem hardy_of_limitC (H : HardyLimitInputC) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} := by
  apply hardy_of_no_one_signed_tail
  intro T hT
  have hint := hyc_moments_integrable
  rcases hT with hp | hn
  · obtain ⟨N, hN⟩ := hyc_tail_moments_pos Xi Xi_continuous Xi_tail_nonzero T hp hint
    obtain ⟨c, hc, hl⟩ := H (2*N)
    have hneg : (-1:ℝ)^(2*N+1) * c < 0 := by
      rw [pow_succ, pow_mul]; norm_num; exact hc
    obtain ⟨α, hα, hlt⟩ := (hyc_exists_alpha _ _ hl).1 hneg
    linarith [hN (2*N) (by omega) α hα]
  · have hint' : ∀ n : ℕ, ∀ α ∈ Ico 0 (Real.pi/4),
        IntegrableOn (fun t => t^(2*n) * (Real.cosh (α * t) * (-Xi t))) (Ioi 0) := by
      intro n α hα
      have := (hint n α hα).neg
      refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp only [Pi.neg_apply]; ring
    have hnz : ∀ T, ∃ t, T < t ∧ -Xi t ≠ 0 := fun T => by
      obtain ⟨t, ht, h⟩ := Xi_tail_nonzero T
      exact ⟨t, ht, neg_ne_zero.mpr h⟩
    obtain ⟨N, hN⟩ := hyc_tail_moments_pos (fun t => -Xi t) Xi_continuous.neg hnz T
      (fun t ht => neg_nonneg.mpr (hn t ht)) hint'
    obtain ⟨c, hc, hl⟩ := H (2*N+1)
    have hpos : 0 < (-1:ℝ)^(2*N+1+1) * c := by
      rw [show 2*N+1+1 = 2*(N+1) by ring, pow_mul]; norm_num; exact hc
    obtain ⟨α, hα, hgt⟩ := (hyc_exists_alpha _ _ hl).2 hpos
    have h := hN (2*N+1) (by omega) α hα
    have e : ∫ t in Ioi 0, t^(2*(2*N+1)) * (Real.cosh (α * t) * (-Xi t))
        = -∫ t in Ioi 0, t^(2*(2*N+1)) * (Real.cosh (α * t) * Xi t) := by
      rw [← integral_neg]; congr 1; funext t; ring
    linarith


open HurwitzZeta Asymptotics Filter Topology Set

/-- Riemann's strip kernel: θ(ix) - 1 - x^{-1/2}  (= 2ψ(x) - x^{-1/2}). -/
noncomputable def hyH (x : ℝ) : ℂ :=
  (((evenKernel 0 x : ℝ) : ℂ) - 1) - ((x ^ (-(1/2:ℝ)) : ℝ) : ℂ)

lemma hyA_top (r : ℝ) :
    (fun x : ℝ => ((evenKernel 0 x : ℝ) : ℂ) - 1) =O[atTop] (fun x : ℝ => x ^ r) := by
  have := (hurwitzEvenFEPair 0).hf_top r
  simpa [hurwitzEvenFEPair] using this

lemma hy_ofReal_rpow_isBigO (l : Filter ℝ) (r : ℝ) :
    (fun x : ℝ => ((x ^ r : ℝ) : ℂ)) =O[l] (fun x : ℝ => x ^ r) :=
  IsBigO.of_bound 1 (Eventually.of_forall fun x => by simp)

lemma hyH_top : hyH =O[atTop] (fun x : ℝ => x ^ (-(1/2:ℝ))) := by
  have h1 := hyA_top (-(1/2:ℝ))
  have h2 := hy_ofReal_rpow_isBigO atTop (-(1/2:ℝ))
  exact h1.sub h2

lemma hy_evenKernel_FE (x : ℝ) (hx : 0 < x) :
    evenKernel 0 x = x ^ (-(1/2:ℝ)) * evenKernel 0 x⁻¹ := by
  have h := evenKernel_functional_equation 0 x
  rw [← evenKernel_eq_cosKernel_of_zero] at h
  rw [h, Real.rpow_neg hx.le, one_div, one_div, one_div]

lemma hyH_zero : hyH =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(0:ℝ))) := by
  have h1 : (fun x : ℝ => ((evenKernel 0 x⁻¹ : ℝ) : ℂ) - 1) =O[𝓝[>] 0]
      (fun x : ℝ => x⁻¹ ^ (-(1/2:ℝ))) :=
    (hyA_top (-(1/2:ℝ))).comp_tendsto tendsto_inv_nhdsGT_zero
  have h2 := hy_ofReal_rpow_isBigO (𝓝[>] (0:ℝ)) (-(1/2:ℝ))
  have h3 := h2.mul h1
  have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have h4 : (fun x : ℝ => ((x ^ (-(1/2:ℝ)) : ℝ) : ℂ) * (((evenKernel 0 x⁻¹ : ℝ) : ℂ) - 1))
      =O[𝓝[>] 0] (fun _ : ℝ => (1:ℝ)) := by
    refine h3.congr' (EventuallyEq.refl _ _) ?_
    filter_upwards [hev] with x hx
    rw [Real.inv_rpow hx.le]
    have : 0 < x ^ (-(1/2:ℝ)) := Real.rpow_pos_of_pos hx _
    field_simp
  have h5 : (fun _ : ℝ => (1:ℂ)) =O[𝓝[>] 0] (fun _ : ℝ => (1:ℝ)) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by simp)
  have h6 := h4.sub h5
  have h7 : (fun x : ℝ => x ^ (-(0:ℝ))) = fun _ => (1:ℝ) := by
    funext x; simp
  rw [h7]
  refine h6.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [hev] with x hx
  simp only [hyH]
  rw [hy_evenKernel_FE x hx]
  push_cast
  ring

lemma hyH_contOn : ContinuousOn hyH (Ioi 0) := by
  unfold hyH
  apply ContinuousOn.sub
  · apply ContinuousOn.sub _ continuousOn_const
    exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_evenKernel 0)
  · apply Complex.continuous_ofReal.comp_continuousOn
    exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))

theorem hyH_mellinConvergent (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1/2) :
    MellinConvergent hyH s :=
  mellinConvergent_of_isBigO_rpow (hyH_contOn.locallyIntegrableOn measurableSet_Ioi)
    hyH_top h1 hyH_zero h0


open MeasureTheory

noncomputable def hyB (x : ℝ) : ℂ := (Ioi (1:ℝ)).indicator (fun x : ℝ => ((x ^ (-(1/2:ℝ)) : ℝ) : ℂ)) x

lemma hyB_hasMellin (s : ℂ) (h1 : s.re < 1/2) : HasMellin hyB s (1 / (1/2 - s)) := by
  have hre : (s - 1 + (-(1/2:ℂ))).re < -1 := by simp; linarith
  have hint := integrableOn_Ioi_cpow_of_lt hre (show (0:ℝ) < 1 by norm_num)
  have hval := integral_Ioi_cpow_of_lt hre (show (0:ℝ) < 1 by norm_num)
  have key : ∀ t ∈ Ioi (0:ℝ), (t:ℂ) ^ (s - 1) • hyB t
      = (Ioi (1:ℝ)).indicator (fun t : ℝ => (t:ℂ) ^ (s - 1 + (-(1/2:ℂ)))) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    by_cases h : t ∈ Ioi (1:ℝ)
    · simp only [hyB, indicator_of_mem h, smul_eq_mul]
      rw [Complex.ofReal_cpow ht0.le, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
      push_cast; ring_nf
    · simp [hyB, indicator_of_notMem h]
  have hsub : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  constructor
  · unfold MellinConvergent
    refine (IntegrableOn.congr_fun ?_ (fun t ht => (key t ht).symm) measurableSet_Ioi)
    refine (integrable_indicator_iff measurableSet_Ioi).mpr ?_
    exact hint.mono_measure Measure.restrict_le_self
  · unfold mellin
    rw [setIntegral_congr_fun measurableSet_Ioi key]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hsub, hval]
    have hne : (s - 1 + (-(1/2:ℂ)) + 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hne2 : (1/2 - s) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp only [Complex.ofReal_one, Complex.one_cpow]
    field_simp
    ring_nf
    rw [show (1 - s*2) = -(-1 + s*2) by ring, inv_neg]

noncomputable def hyA (x : ℝ) : ℂ := (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) x

lemma hy_fmodif_ae :
    (hurwitzEvenFEPair 0).f_modif =ᵐ[MeasureTheory.volume.restrict (Ioi 0)]
      (fun x => hyH x + hyA x + hyB x) := by
  have hne : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Ioi (0:ℝ))), x ≠ 1 := by
    apply MeasureTheory.ae_restrict_of_ae
    have := (Set.countable_singleton (1:ℝ)).ae_notMem MeasureTheory.volume
    simpa using this
  filter_upwards [hne, MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx1 hx0
  have hx0' : (0:ℝ) < x := hx0
  simp only [WeakFEPair.f_modif, hyH, hyA, hyB, Pi.add_apply, hurwitzEvenFEPair]
  rcases lt_or_gt_of_ne hx1 with h | h
  · have m1 : x ∉ Ioi (1:ℝ) := by simp; linarith
    have m2 : x ∈ Ioo (0:ℝ) 1 := ⟨hx0', h⟩
    have m3 : x ∈ Ioc (0:ℝ) 1 := ⟨hx0', h.le⟩
    simp [indicator_of_notMem m1, indicator_of_mem m2, indicator_of_mem m3] <;> ring
  · have m1 : x ∈ Ioi (1:ℝ) := h
    have m2 : x ∉ Ioo (0:ℝ) 1 := by simp; intro _; linarith
    have m3 : x ∉ Ioc (0:ℝ) 1 := by simp; intro _; linarith
    simp [indicator_of_mem m1, indicator_of_notMem m2, indicator_of_notMem m3]

/-- On the strip 0 < Re s < 1/2 the Mellin transform of the strip kernel is the completed pair Λ. -/
theorem hyH_mellin (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1/2) :
    mellin hyH s = (hurwitzEvenFEPair 0).Λ s := by
  have hA : HasMellin hyA s (1 / s) := hasMellin_one_Ioc h0
  have hB := hyB_hasMellin s h1
  have hH := hyH_mellinConvergent s h0 h1
  have hHA := hasMellin_add hH hA.1
  have hHAB := hasMellin_add hHA.1 hB.1
  have hm : mellin (hurwitzEvenFEPair 0).f_modif s = mellin (fun x => hyH x + hyA x + hyB x) s := by
    unfold mellin
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioi ?_
    have := hy_fmodif_ae
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioi] at this
    filter_upwards [this] with x hx hx0
    rw [hx hx0]
  have e0 : (hurwitzEvenFEPair 0).Λ s = mellin (hurwitzEvenFEPair 0).f_modif s - 1/s - 1/(1/2 - s) := by
    rw [WeakFEPair.Λ, WeakFEPair.Λ₀]
    simp [hurwitzEvenFEPair]
  rw [e0, hm, hHAB.2, hHA.2, hA.2, hB.2]
  ring



/-! ## Mellin inversion on the critical line: Fourier transform of Xi = theta kernel -/

lemma hy_Lam_pair (w : ℂ) : (hurwitzEvenFEPair 0).Λ w = 2 * completedRiemannZeta (2*w) := by
  have : completedRiemannZeta (2*w) = (hurwitzEvenFEPair 0).Λ (2*w/2) / 2 := rfl
  rw [this, show 2*w/2 = w by ring]
  ring

lemma hy_mellin_line (y : ℝ) : mellin hyH (((1/4:ℝ):ℂ) + y * Complex.I) = 2 * (Xi (2*y) : ℂ) := by
  rw [hyH_mellin _ (by simp) (by simp; norm_num), hy_Lam_pair, ← Xi_ofReal_eq]
  congr 2
  push_cast
  ring

lemma hy_Xi_intOn : IntegrableOn Xi (Ioi 0) := by
  have h := hyc_moments_integrable 0 0 ⟨le_rfl, by positivity⟩
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp

lemma hy_Xi_int : Integrable Xi := by
  have hg : Integrable ((Ioi (0:ℝ)).indicator Xi) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hy_Xi_intOn
  have hg' : Integrable (fun t => (Ioi (0:ℝ)).indicator Xi (-t)) := hg.comp_neg
  refine (hg.add hg').congr ?_
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    have := (Set.countable_singleton (0:ℝ)).ae_notMem volume
    simpa using this
  filter_upwards [hne] with t ht
  rcases lt_or_gt_of_ne ht with h | h
  · have m1 : t ∉ Ioi (0:ℝ) := by simp; linarith
    have m2 : -t ∈ Ioi (0:ℝ) := by simp; linarith
    simp [indicator_of_notMem m1, indicator_of_mem m2, Xi_even]
  · have m1 : t ∈ Ioi (0:ℝ) := h
    have m2 : -t ∉ Ioi (0:ℝ) := by simp; linarith
    simp [indicator_of_mem m1, indicator_of_notMem m2]

lemma hy_vert_int : Complex.VerticalIntegrable (mellin hyH) (1/4) volume := by
  unfold Complex.VerticalIntegrable
  have h := ((hy_Xi_int.ofReal (𝕜 := ℂ)).comp_mul_left' (two_ne_zero (α := ℝ))).const_mul 2
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [hy_mellin_line]
  first | rfl | (push_cast; ring) | simp

lemma hy_cpow_exp (u : ℝ) (w : ℂ) : ((Real.exp (2*u) : ℝ) : ℂ) ^ w = Complex.exp (2*u*w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  push_cast; ring_nf

/-- Fourier transform of Xi on the real line is the theta kernel (Riemann/Hardy):
    ∫ e^{-iut} Ξ(t) dt = 2π e^{u/2} (θ(e^{2u}) - 1 - e^{-u}). -/
theorem hy_inversion (u : ℝ) :
    ∫ t : ℝ, Complex.exp (-Complex.I * u * t) * (Xi t : ℂ)
      = 2 * Real.pi * Complex.exp (u/2) * hyH (Real.exp (2*u)) := by
  have hx : 0 < Real.exp (2*u) := Real.exp_pos _
  have hc : ContinuousAt hyH (Real.exp (2*u)) := hyH_contOn.continuousAt (Ioi_mem_nhds hx)
  have hconv := hyH_mellinConvergent ((1/4:ℝ):ℂ) (by simp) (by simp; norm_num)
  have hinv := mellinInv_mellin_eq (1/4) hyH hx hconv hy_vert_int hc
  rw [← hinv, mellinInv]
  have e1 : ∀ y : ℝ, ((Real.exp (2*u) : ℝ) : ℂ) ^ (-(((1/4:ℝ):ℂ) + y * Complex.I)) •
      mellin hyH (((1/4:ℝ):ℂ) + y * Complex.I)
      = (2 * Complex.exp (-(u/2:ℂ))) *
          (fun t : ℝ => Complex.exp (-Complex.I * u * t) * (Xi t : ℂ)) (2 * y) := by
    intro y
    rw [hy_cpow_exp, hy_mellin_line, smul_eq_mul]
    simp only
    rw [show (2 * (u:ℂ) * -(((1/4:ℝ):ℂ) + y * Complex.I))
        = -(u/2:ℂ) + (-Complex.I * u * ((2*y : ℝ) : ℂ)) by push_cast; ring, Complex.exp_add]
    ring
  simp_rw [e1]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun t : ℝ => Complex.exp (-Complex.I * u * t) * (Xi t : ℂ)) 2]
  generalize (∫ t : ℝ, Complex.exp (-Complex.I * u * t) * (Xi t : ℂ)) = J
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hE : Complex.exp (u/2:ℂ) * Complex.exp (-(u/2:ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  simp only [Complex.real_smul, abs_inv, abs_two]
  push_cast
  field_simp
  first
  | linear_combination (-J) * hE
  | linear_combination J * hE
  | linear_combination (-2 * (Real.pi:ℂ) * J) * hE
  | linear_combination (2 * (Real.pi:ℂ) * J) * hE
  | linear_combination (-4 * (Real.pi:ℂ) * J) * hE
  | linear_combination (4 * (Real.pi:ℂ) * J) * hE
  | linear_combination (-2 * J) * hE
  | linear_combination (2 * J) * hE



/-! ## D: the Fourier-Laplace transform of Xi and its derivatives on the strip |Im z| < π/4 -/

lemma hy_even_int (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t) (h : IntegrableOn f (Ioi 0)) :
    Integrable f := by
  have hg : Integrable ((Ioi (0:ℝ)).indicator f) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h
  have hg' : Integrable (fun t => (Ioi (0:ℝ)).indicator f (-t)) := hg.comp_neg
  refine (hg.add hg').congr ?_
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    have := (Set.countable_singleton (0:ℝ)).ae_notMem volume
    simpa using this
  filter_upwards [hne] with t ht
  rcases lt_or_gt_of_ne ht with h | h
  · have m1 : t ∉ Ioi (0:ℝ) := by simp; linarith
    have m2 : -t ∈ Ioi (0:ℝ) := by simp; linarith
    simp [indicator_of_notMem m1, indicator_of_mem m2, hf]
  · have m1 : t ∈ Ioi (0:ℝ) := h
    have m2 : -t ∉ Ioi (0:ℝ) := by simp; linarith
    simp [indicator_of_mem m1, indicator_of_notMem m2]

/-- weighted integrability: |t|^k e^{β|t|} |Ξ(t)| for 0 ≤ β < π/4 -/
lemma hy_wint (k : ℕ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β < Real.pi/4) :
    Integrable (fun t : ℝ => |t|^k * Real.exp (β * |t|) * |Xi t|) := by
  apply hy_even_int
  · intro t; simp [Xi_even]
  · have h0 := hyc_moments_integrable 0 β ⟨hβ0, hβ⟩
    have h1 := hyc_moments_integrable k β ⟨hβ0, hβ⟩
    have hs := (h0.norm.add h1.norm).const_mul 2
    have hcont : Continuous (fun t : ℝ => |t|^k * Real.exp (β * |t|) * |Xi t|) := by
      have := Xi_continuous; fun_prop
    refine hs.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    rw [abs_of_pos ht0]
    have hc : Real.exp (β * t) ≤ 2 * Real.cosh (β * t) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(β * t))]
    have hpow : t^k ≤ t^(2*0) + t^(2*k) := by
      rcases le_or_gt t 1 with h | h
      · have : t^k ≤ 1 := pow_le_one₀ ht0.le h
        simp; linarith [pow_nonneg ht0.le (2*k)]
      · have : t^k ≤ t^(2*k) := pow_le_pow_right₀ h.le (by omega)
        simp; linarith
    simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.cosh_pos _), abs_pow, abs_of_pos ht0]
    have hX := abs_nonneg (Xi t)
    have hC := Real.cosh_pos (β * t)
    have hE := Real.exp_pos (β * t)
    calc t^k * Real.exp (β * t) * |Xi t|
        ≤ (t^(2*0) + t^(2*k)) * (2 * Real.cosh (β * t)) * |Xi t| := by gcongr
      _ = 2 * (t^(2*0) * (Real.cosh (β * t) * |Xi t|) + t^(2*k) * (Real.cosh (β * t) * |Xi t|)) := by ring
      _ ≤ _ := by simp only [Pi.add_apply, abs_of_pos ht0]; exact le_rfl

noncomputable def hyR (m : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (-I * t)^m * Complex.exp (-I * z * t) * (Xi t : ℂ)

lemma hy_norm_exp_le (z : ℂ) (β : ℝ) (hz : |z.im| ≤ β) (t : ℝ) :
    ‖Complex.exp (-I * z * t)‖ ≤ Real.exp (β * |t|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have : (-I * z * t).re = z.im * t := by simp
  rw [this]
  calc z.im * t ≤ |z.im * t| := le_abs_self _
    _ = |z.im| * |t| := abs_mul _ _
    _ ≤ β * |t| := by gcongr

lemma hy_integrand_bound (m : ℕ) (z : ℂ) (β : ℝ) (hz : |z.im| ≤ β) (t : ℝ) :
    ‖(-I * t)^m * Complex.exp (-I * z * t) * (Xi t : ℂ)‖ ≤ |t|^m * Real.exp (β * |t|) * |Xi t| := by
  rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr
  exact hy_norm_exp_le z β hz t

theorem hyR_hasDerivAt (m : ℕ) (z₀ : ℂ) (hz : |z₀.im| < Real.pi/4) :
    HasDerivAt (hyR m) (hyR (m+1) z₀) z₀ := by
  set ε := (Real.pi/4 - |z₀.im|) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set β := |z₀.im| + ε with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β < Real.pi/4 := by rw [hβ, hε]; linarith
  have hball : ∀ z ∈ Metric.ball z₀ ε, |z.im| ≤ β := by
    intro z hzb
    have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have h2 : ‖z - z₀‖ < ε := by rwa [Metric.mem_ball, dist_eq_norm] at hzb
    have := abs_sub_abs_le_abs_sub z.im z₀.im
    rw [hβ]; linarith
  have hcont : ∀ k : ℕ, ∀ z : ℂ, Continuous (fun t : ℝ => (-I * t)^k * Complex.exp (-I * z * t) * (Xi t : ℂ)) := by
    intro k z
    have := Xi_continuous
    fun_prop
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z t => (-I * (t:ℂ))^m * Complex.exp (-I * z * t) * (Xi t : ℂ))
    (F' := fun z t => (-I * (t:ℂ))^(m+1) * Complex.exp (-I * z * t) * (Xi t : ℂ))
    (bound := fun t => |t|^(m+1) * Real.exp (β * |t|) * |Xi t|)
    (x₀ := z₀) (Metric.ball_mem_nhds z₀ hε0)
    (Eventually.of_forall fun z => (hcont m z).aestronglyMeasurable)
    ((hy_wint m (|z₀.im|) (abs_nonneg _) hz).mono' (hcont m z₀).aestronglyMeasurable
      (Eventually.of_forall fun t => hy_integrand_bound m z₀ _ le_rfl t))
    (hcont (m+1) z₀).aestronglyMeasurable
    (Eventually.of_forall fun t z hzb => hy_integrand_bound (m+1) z β (hball z hzb) t)
    (hy_wint (m+1) β hβ0 hβ1)
    (Eventually.of_forall fun t z _ => by
      have h1 : HasDerivAt (fun z : ℂ => -I * z * t) (-I * t) z := by
        have := ((hasDerivAt_id z).const_mul (-I)).mul_const (t:ℂ)
        simpa using this
      have h2 := h1.cexp
      have h3 := (h2.const_mul ((-I * (t:ℂ))^m)).mul_const (Xi t : ℂ)
      convert h3 using 1
      ring)
  exact key.2



/-! ## E: analytic continuation of the inversion identity to the strip -/

def hyS : Set ℂ := {z : ℂ | |z.im| < Real.pi/4}

lemma hyS_open : IsOpen hyS :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma hyS_convex : Convex ℝ hyS := by
  intro x hx y hy a b ha hb hab
  simp only [hyS, mem_setOf_eq] at *
  have : (a • x + b • y).im = a * x.im + b * y.im := by simp
  rw [this]
  calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * (Real.pi/4) + b * (Real.pi/4) := by
      rcases ha.lt_or_eq with ha' | ha'
      · have := mul_lt_mul_of_pos_left hx ha'
        have := mul_le_mul_of_nonneg_left hy.le hb
        linarith
      · subst ha'
        have hb1 : b = 1 := by linarith
        subst hb1; simp; linarith
    _ = Real.pi/4 := by rw [← add_mul, hab, one_mul]

lemma hyR_iter (m : ℕ) : ∀ z ∈ hyS, iteratedDeriv m (hyR 0) z = hyR m z := by
  induction m with
  | zero => intro z _; simp
  | succ m ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (hyR 0) =ᶠ[𝓝 z] hyR m := by
      filter_upwards [hyS_open.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    exact (hyR_hasDerivAt m z hz).deriv

lemma hyR_analytic : AnalyticOnNhd ℂ (hyR 0) hyS := by
  apply DifferentiableOn.analyticOnNhd _ hyS_open
  intro z hz
  exact (hyR_hasDerivAt 0 z hz).differentiableAt.differentiableWithinAt

/-- the theta kernel continued to the strip -/
noncomputable def hyK (z : ℂ) : ℂ :=
  2 * Real.pi * (Complex.exp (z/2) * jacobiTheta₂ 0 (I * Complex.exp (2*z))
    - Complex.exp (z/2) - Complex.exp (-(z/2)))

lemma hy_im_pos (z : ℂ) (hz : z ∈ hyS) : 0 < (I * Complex.exp (2*z)).im := by
  have h1 : (I * Complex.exp (2*z)).im = (Complex.exp (2*z)).re := by simp
  rw [h1, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  simp only [hyS, mem_setOf_eq] at hz
  have : (2*z).im = 2 * z.im := by simp
  rw [this]
  constructor <;> [skip; skip] <;> cases abs_lt.mp hz <;> linarith

lemma hyK_analytic : AnalyticOnNhd ℂ hyK hyS := by
  apply DifferentiableOn.analyticOnNhd _ hyS_open
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold hyK
  have hθ : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta₂ 0 (I * Complex.exp (2*z))) z := by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => I * Complex.exp (2*z)) z := by fun_prop
    exact (differentiableAt_jacobiTheta₂_snd 0 (hy_im_pos z hz)).comp z h1
  have := hθ
  fun_prop

lemma hy_evenKernel_theta (x : ℝ) : ((evenKernel 0 x : ℝ) : ℂ) = jacobiTheta₂ 0 (I * x) := by
  have h := evenKernel_def 0 x
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, neg_zero, zero_pow two_ne_zero,
    Complex.exp_zero, one_mul] at h
  have h0 : ((0:ℝ) : UnitAddCircle) = 0 := by simp
  rw [h0] at h
  rw [h]

lemma hyR_eq_K_real (u : ℝ) : hyR 0 u = hyK u := by
  have h := hy_inversion u
  unfold hyR
  simp only [pow_zero, one_mul]
  rw [h, hyK, hyH, hy_evenKernel_theta]
  have hr : (Real.exp (2*u)) ^ (-(1/2:ℝ)) = Real.exp (-u) := by
    rw [← Real.exp_mul]; ring_nf
  rw [hr]
  push_cast
  have e1 : Complex.exp (u/2) * Complex.exp (-u) = Complex.exp (-(u/2)) := by
    rw [← Complex.exp_add]; ring_nf
  linear_combination (-2 * (Real.pi:ℂ)) * e1

theorem hyR_eq_K : Set.EqOn (hyR 0) hyK hyS := by
  have h0 : (0:ℂ) ∈ hyS := by simp [hyS]; positivity
  apply hyR_analytic.eqOn_of_preconnected_of_frequently_eq hyK_analytic hyS_convex.isPreconnected h0
  have ht : Filter.Tendsto (fun n : ℕ => ((1/((n:ℝ)+1) : ℝ) : ℂ)) Filter.atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
      rw [Complex.ofReal_zero] at h2
      exact h2
    · refine Eventually.of_forall fun n => ?_
      simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
      positivity
  apply ht.frequently
  exact Frequently.of_forall fun n => hyR_eq_K_real _



/-! ## F: Hardy moments are derivatives of the transform at iα -/

lemma hy_even_integral (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t) (h : IntegrableOn f (Ioi 0)) :
    ∫ t, f t = 2 * ∫ t in Ioi 0, f t := by
  have hg : Integrable ((Ioi (0:ℝ)).indicator f) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h
  have hg' : Integrable (fun t => (Ioi (0:ℝ)).indicator f (-t)) := hg.comp_neg
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    have := (Set.countable_singleton (0:ℝ)).ae_notMem volume
    simpa using this
  have hae : f =ᵐ[volume] fun t => (Ioi (0:ℝ)).indicator f t + (Ioi (0:ℝ)).indicator f (-t) := by
    filter_upwards [hne] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · have m1 : t ∉ Ioi (0:ℝ) := by simp; linarith
      have m2 : -t ∈ Ioi (0:ℝ) := by simp; linarith
      simp [indicator_of_notMem m1, indicator_of_mem m2, hf]
    · have m1 : t ∈ Ioi (0:ℝ) := h
      have m2 : -t ∉ Ioi (0:ℝ) := by simp; linarith
      simp [indicator_of_mem m1, indicator_of_notMem m2]
  rw [integral_congr_ae hae, integral_add hg hg',
    integral_neg_eq_self (fun t => (Ioi (0:ℝ)).indicator f t), integral_indicator measurableSet_Ioi]
  ring

lemma hy_odd_integral (f : ℝ → ℝ) (hf : ∀ t, f (-t) = -f t) : ∫ t, f t = 0 := by
  have h := integral_neg_eq_self f volume
  simp only [hf, integral_neg] at h
  linarith

lemma hy_moment_real (n : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα : α < Real.pi/4) :
    ∫ t : ℝ, t^(2*n) * Real.exp (α * t) * Xi t
      = 2 * ∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t) := by
  have hI := hy_wint (2*n) α hα0 hα
  have hcont : ∀ g : ℝ → ℝ, Continuous g → Continuous (fun t : ℝ => t^(2*n) * g t * Xi t) := by
    intro g hg; have := Xi_continuous; fun_prop
  have hdom : ∀ g : ℝ → ℝ, Continuous g → (∀ t, |g t| ≤ Real.exp (α * |t|)) →
      Integrable (fun t : ℝ => t^(2*n) * g t * Xi t) := by
    intro g hg hb
    refine hI.mono' (hcont g hg).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, pow_abs]
    gcongr
    exact hb t
  have hch : ∀ t : ℝ, |Real.cosh (α * t)| ≤ Real.exp (α * |t|) := by
    intro t
    rw [abs_of_pos (Real.cosh_pos _), ← Real.cosh_abs, abs_mul, abs_of_nonneg hα0]
    exact cosh_le_exp_of_nonneg _ (by positivity)
  have hsh : ∀ t : ℝ, |Real.sinh (α * t)| ≤ Real.exp (α * |t|) := by
    intro t
    rw [Real.abs_sinh, abs_mul, abs_of_nonneg hα0]
    have := Real.cosh_pos (α * |t|)
    rw [Real.sinh_eq, Real.exp_neg] at *
    have h1 := Real.exp_pos (α * |t|)
    have h2 : 0 < (Real.exp (α * |t|))⁻¹ := inv_pos.mpr h1
    linarith
  have hC := hdom (fun t => Real.cosh (α * t)) (by fun_prop) hch
  have hS := hdom (fun t => Real.sinh (α * t)) (by fun_prop) hsh
  have e : (fun t : ℝ => t^(2*n) * Real.exp (α * t) * Xi t)
      = fun t => t^(2*n) * Real.cosh (α * t) * Xi t + t^(2*n) * Real.sinh (α * t) * Xi t := by
    funext t; rw [← Real.cosh_add_sinh (α * t)]; ring
  rw [e, integral_add hC hS]
  rw [hy_odd_integral (fun t => t^(2*n) * Real.sinh (α * t) * Xi t) (by
    intro t; simp only [mul_neg, Real.sinh_neg, Xi_even, Even.neg_pow (even_two_mul n)]; ring)]
  rw [add_zero, hy_even_integral (fun t => t^(2*n) * Real.cosh (α * t) * Xi t) (by
    intro t; simp only [mul_neg, Real.cosh_neg, Xi_even, Even.neg_pow (even_two_mul n)])
    (hC.integrableOn)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => by ring)

theorem hy_moment_eq (n : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα : α < Real.pi/4) :
    ((∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t) : ℝ) : ℂ)
      = (-1)^n / 2 * iteratedDeriv (2*n) hyK (I * α) := by
  have hz : I * (α:ℂ) ∈ hyS := by
    simp [hyS, abs_of_nonneg hα0]; exact hα
  have hK : iteratedDeriv (2*n) hyK (I * α) = hyR (2*n) (I * α) := by
    have hev : hyK =ᶠ[𝓝 (I * (α:ℂ))] hyR 0 := by
      filter_upwards [hyS_open.mem_nhds hz] with w hw
      exact (hyR_eq_K hw).symm
    rw [hev.iteratedDeriv_eq, hyR_iter (2*n) _ hz]
  rw [hK, hyR]
  have hpt : ∀ t : ℝ, (-I * t)^(2*n) * Complex.exp (-I * (I * α) * t) * (Xi t : ℂ)
      = (-1)^n * ((t^(2*n) * Real.exp (α * t) * Xi t : ℝ) : ℂ) := by
    intro t
    have h1 : (-I * (t:ℂ))^(2*n) = (-1)^n * (t:ℂ)^(2*n) := by
      rw [pow_mul, pow_mul, show (-I * (t:ℂ))^2 = -1 * (t:ℂ)^2 by
        rw [mul_pow, neg_pow, Complex.I_sq]; ring, mul_pow]
    have h2 : -I * (I * (α:ℂ)) * t = ((α * t : ℝ) : ℂ) := by
      push_cast; rw [show -I * (I * (α:ℂ)) * t = -(I*I) * α * t by ring, Complex.I_mul_I]; ring
    rw [h1, h2, ← Complex.ofReal_exp]
    push_cast; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_complex_ofReal, hy_moment_real n α hα0 hα]
  have hn : ((-1:ℂ))^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
  push_cast
  linear_combination (-(((∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t) : ℝ) : ℂ))) * hn


open Complex

/-- the constant: ∑ over ℤ of exp(-π n² + π n) -/
noncomputable def hyC : ℝ := ∑' n : ℤ, Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n)

lemma hy_term_norm_one (n : ℤ) :
    ‖jacobiTheta₂_term n (-I/2) I‖ = Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n) := by
  rw [norm_jacobiTheta₂_term]
  congr 1
  simp
  ring

lemma hy_summable_C : Summable (fun n : ℤ => Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n)) := by
  have h : Summable (fun n : ℤ => jacobiTheta₂_term n (-I/2) I) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr (by simp)
  have h2 := summable_norm_iff.mpr h
  simpa [hy_term_norm_one] using h2

lemma hy_int_nonneg (n : ℤ) : (0:ℝ) ≤ (n:ℝ)^2 - n := by
  have : (0:ℤ) ≤ n^2 - n := by nlinarith [sq_nonneg (n:ℤ), sq_nonneg (n-1)]
  rcases le_or_gt n 0 with h | h
  · have h0 : (n:ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith [sq_nonneg (n:ℝ)]
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast h
    nlinarith

lemma hy_term_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℤ) :
    ‖jacobiTheta₂_term n (-I / (2*δ)) (I / δ)‖ ≤ Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n) := by
  rw [norm_jacobiTheta₂_term]
  apply Real.exp_le_exp.mpr
  have him1 : (I / (δ:ℂ)).im = 1/δ := by
    rw [show I / (δ:ℂ) = ((1/δ : ℝ) : ℂ) * I by push_cast; ring]
    simp
  have him2 : (-I / (2*(δ:ℂ))).im = -(1/(2*δ)) := by
    rw [show -I / (2*(δ:ℂ)) = ((-(1/(2*δ)) : ℝ) : ℂ) * I by push_cast; ring]
    simp
  rw [him1, him2]
  have hn := hy_int_nonneg n
  have hinv : 1 ≤ 1/δ := by rw [le_div_iff₀ hδ]; linarith
  have e : -Real.pi * (n:ℝ)^2 * (1/δ) - 2 * Real.pi * n * (-(1/(2*δ)))
      = -(Real.pi * ((n:ℝ)^2 - n)) * (1/δ) := by field_simp; ring
  rw [e]
  have hp : 0 ≤ Real.pi * ((n:ℝ)^2 - n) := mul_nonneg Real.pi_pos.le hn
  nlinarith

lemma hy_theta_dual_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖jacobiTheta₂ (-I / (2*δ)) (I / δ)‖ ≤ hyC := by
  have him : 0 < (I / (δ:ℂ)).im := by
    rw [show I / (δ:ℂ) = ((1/δ : ℝ) : ℂ) * I by push_cast; ring]
    simp; positivity
  have hs : Summable (fun n : ℤ => jacobiTheta₂_term n (-I / (2*δ)) (I / δ)) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr him
  rw [jacobiTheta₂]
  calc ‖∑' n : ℤ, jacobiTheta₂_term n (-I / (2*δ)) (I / δ)‖
      ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / (2*δ)) (I / δ)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_iff.mpr hs)
    _ ≤ hyC := Summable.tsum_le_tsum (fun n => hy_term_bound δ hδ hδ1 n)
        (summable_norm_iff.mpr hs) hy_summable_C

/-- Theta boundary behaviour at the cusp 1: the alternating theta sum
    θ₂(1/2, iδ) = ∑ (-1)^n e^{-π n² δ} is O(δ^{-1/2} e^{-π/(4δ)}). -/
theorem hy_theta_half_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖jacobiTheta₂ (1/2) (I * δ)‖ ≤ hyC * Real.exp (-Real.pi / (4*δ)) / Real.sqrt δ := by
  have hδc : (δ:ℂ) ≠ 0 := ofReal_ne_zero.mpr hδ.ne'
  rw [jacobiTheta₂_functional_equation]
  have e1 : -I * (I * (δ:ℂ)) = (δ:ℂ) := by
    have : -I * (I * (δ:ℂ)) = -(I*I) * δ := by ring
    rw [this, I_mul_I]; ring
  have e2 : (1/2:ℂ) / (I * δ) = -I / (2*δ) := by
    field_simp
    ring_nf
    rw [I_sq]; ring
  have e3 : (-1:ℂ) / (I * δ) = I / δ := by
    field_simp
    ring_nf
    rw [I_sq]
  have e4 : -(Real.pi:ℂ) * I * (1/2)^2 / (I * δ) = ((-Real.pi / (4*δ) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [e1, e2, e3, e4]
  have hsq : ‖(δ:ℂ) ^ (1/2:ℂ)‖ = Real.sqrt δ := by
    rw [norm_cpow_eq_rpow_re_of_pos hδ]
    simp [Real.sqrt_eq_rpow]
  rw [norm_mul, norm_mul, norm_div, norm_one, hsq, norm_exp_ofReal]
  have hb := hy_theta_dual_bound δ hδ hδ1
  have hsp : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hE := Real.exp_pos (-Real.pi / (4*δ))
  rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hsp]
  nlinarith [norm_nonneg (jacobiTheta₂ (-I / (2*δ)) (I / δ))]



/-! ## G1/G2: theta at the cusp, general σ in the upper half-plane -/

lemma hy_term_shift (n : ℤ) (τ : ℂ) :
    jacobiTheta₂_term n 0 τ = jacobiTheta₂_term n (1/2) (τ + 1) := by
  unfold jacobiTheta₂_term
  have h : ∃ k : ℤ, (n:ℤ)^2 + n = 2 * k := by
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨n * k + k, by subst hk; ring⟩
    · exact ⟨n * (k + 1), by subst hk; ring⟩
  obtain ⟨k, hk⟩ := h
  have hk' : ((n:ℂ))^2 + n = 2 * k := by exact_mod_cast hk
  have : 2 * ↑Real.pi * I * (n:ℂ) * (1/2) + ↑Real.pi * I * (n:ℂ)^2 * (τ + 1)
      = (2 * ↑Real.pi * I * (n:ℂ) * 0 + ↑Real.pi * I * (n:ℂ)^2 * τ) + (k:ℂ) * (2 * ↑Real.pi * I) := by
    linear_combination (↑Real.pi * I) * hk'
  rw [this, Complex.exp_add (2 * ↑Real.pi * I * (n:ℂ) * 0 + ↑Real.pi * I * (n:ℂ)^2 * τ),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem hy_theta_shift (τ : ℂ) : jacobiTheta₂ 0 τ = jacobiTheta₂ (1/2) (τ + 1) := by
  unfold jacobiTheta₂
  exact tsum_congr (fun n => hy_term_shift n τ)

lemma hy_term_bound_gen (σ : ℂ) (Y : ℝ) (hY : Y = (-1/σ).im) (hY1 : 1 ≤ Y) (n : ℤ) :
    ‖jacobiTheta₂_term n ((1/2) / σ) (-1/σ)‖ ≤ Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n) := by
  rw [norm_jacobiTheta₂_term]
  apply Real.exp_le_exp.mpr
  have him2 : ((1/2) / σ).im = -(Y/2) := by
    rw [hY, show (1/2:ℂ)/σ = -(1/2) * (-1/σ) by ring]
    simp <;> ring
  rw [← hY, him2]
  have hn := hy_int_nonneg n
  have e : -Real.pi * (n:ℝ)^2 * Y - 2 * Real.pi * n * (-(Y/2))
      = -(Real.pi * ((n:ℝ)^2 - n)) * Y := by ring
  rw [e]
  have hp : 0 ≤ Real.pi * ((n:ℝ)^2 - n) := mul_nonneg Real.pi_pos.le hn
  nlinarith

theorem hy_theta_half_gen (σ : ℂ) (hσ : 0 < σ.im) (hY1 : 1 ≤ (-1/σ).im) :
    ‖jacobiTheta₂ (1/2) σ‖ ≤ hyC * Real.exp (-(Real.pi/4) * (-1/σ).im) / ‖-I * σ‖ ^ (1/2:ℝ) := by
  have hσ0 : σ ≠ 0 := by intro h; rw [h] at hσ; simp at hσ
  rw [jacobiTheta₂_functional_equation]
  have hs : Summable (fun n : ℤ => jacobiTheta₂_term n ((1/2) / σ) (-1/σ)) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr (by linarith)
  have hb : ‖jacobiTheta₂ ((1/2) / σ) (-1/σ)‖ ≤ hyC := by
    rw [jacobiTheta₂]
    calc ‖∑' n : ℤ, jacobiTheta₂_term n ((1/2) / σ) (-1/σ)‖
        ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n ((1/2) / σ) (-1/σ)‖ :=
          norm_tsum_le_tsum_norm (summable_norm_iff.mpr hs)
      _ ≤ hyC := Summable.tsum_le_tsum (fun n => hy_term_bound_gen σ _ rfl hY1 n)
          (summable_norm_iff.mpr hs) hy_summable_C
  have hE : ‖Complex.exp (-↑Real.pi * I * (1/2) ^ 2 / σ)‖ = Real.exp (-(Real.pi/4) * (-1/σ).im) := by
    rw [Complex.norm_exp]
    congr 1
    rw [show -↑Real.pi * I * (1/2:ℂ) ^ 2 / σ = ((Real.pi/4 : ℝ) : ℂ) * (I * (-1/σ)) by
      push_cast; field_simp; ring]
    rw [Complex.re_ofReal_mul]
    simp
  have hnz : (-I * σ) ≠ 0 := mul_ne_zero (by simp) hσ0
  have hpow : ‖(-I * σ) ^ (1/2:ℂ)‖ = ‖-I * σ‖ ^ (1/2:ℝ) := by
    have hre : (0:ℝ) < (-I * σ).re := by simp; exact hσ
    rw [Complex.norm_cpow_of_ne_zero hnz]
    have harg : |(-I * σ).arg| < Real.pi / 2 := by
      rw [Complex.abs_arg_lt_pi_div_two_iff]; left; exact hre
    simp
  rw [norm_mul, norm_mul, norm_div, norm_one, hpow, hE]
  have hp : 0 < ‖-I * σ‖ ^ (1/2:ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hnz) _
  have hE0 := Real.exp_pos (-(Real.pi/4) * (-1/σ).im)
  rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
  nlinarith [norm_nonneg (jacobiTheta₂ ((1/2) / σ) (-1/σ))]



/-! ## G3: geometry of σ(z) = I e^{2z} + 1 near the boundary point z = iπ/4 -/

noncomputable def hySig (z : ℂ) : ℂ := I * Complex.exp (2 * z) + 1

lemma hySig_eq (δ : ℝ) (w : ℂ) :
    hySig (I * ((Real.pi/4 - δ : ℝ) : ℂ) + w) = 1 - Complex.exp (-2 * I * δ + 2 * w) := by
  unfold hySig
  have h : 2 * (I * ((Real.pi/4 - δ : ℝ) : ℂ) + w) = ((Real.pi/2 : ℝ) : ℂ) * I + (-2 * I * δ + 2 * w) := by
    push_cast; ring
  rw [h, Complex.exp_add]
  have hI : Complex.exp (((Real.pi/2 : ℝ) : ℂ) * I) = I := by
    rw [show ((Real.pi/2 : ℝ) : ℂ) * I = (Real.pi/2 : ℂ) * I by push_cast; ring]
    rw [Complex.exp_mul_I]
    rw [show (Real.pi/2 : ℂ) = ((Real.pi/2 : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [hI]
  have : I * (I * Complex.exp (-2 * I * δ + 2 * w)) = -(Complex.exp (-2 * I * δ + 2 * w)) := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  rw [this]; ring

theorem hySig_bounds (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/32) (w : ℂ) (hw : ‖w‖ ≤ δ/2) :
    δ/2 ≤ (hySig (I * ((Real.pi/4 - δ : ℝ) : ℂ) + w)).im ∧
    ‖hySig (I * ((Real.pi/4 - δ : ℝ) : ℂ) + w)‖ ≤ 4 * δ := by
  rw [hySig_eq]
  set ζ : ℂ := -2 * I * δ + 2 * w with hζ
  have hζn : ‖ζ‖ ≤ 3 * δ := by
    calc ‖ζ‖ ≤ ‖-2 * I * (δ:ℂ)‖ + ‖2 * w‖ := norm_add_le _ _
      _ = 2 * δ + 2 * ‖w‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg]; simp [abs_of_pos hδ]
      _ ≤ 3 * δ := by linarith
  have hζ1 : ‖ζ‖ ≤ 1 := by linarith
  have hE := Complex.norm_exp_sub_one_sub_id_le hζ1
  set E := Complex.exp ζ - 1 - ζ with hEdef
  have hσ : 1 - Complex.exp ζ = -ζ - E := by rw [hEdef]; ring
  rw [hσ]
  have hEn : ‖E‖ ≤ 9 * δ^2 := by
    calc ‖E‖ ≤ ‖ζ‖^2 := hE
      _ ≤ (3*δ)^2 := by gcongr
      _ = 9 * δ^2 := by ring
  constructor
  · have hEim : E.im ≤ 9 * δ^2 := (Complex.im_le_norm E).trans hEn
    have hwim : w.im ≤ δ/2 := (Complex.im_le_norm w).trans hw
    have hzim : ζ.im = -2 * δ + 2 * w.im := by rw [hζ]; simp
    have : (-ζ - E).im = 2 * δ - 2 * w.im - E.im := by simp [hzim]; ring
    rw [this]
    nlinarith
  · calc ‖-ζ - E‖ ≤ ‖-ζ‖ + ‖E‖ := norm_sub_le _ _
      _ ≤ 3 * δ + 9 * δ^2 := by rw [norm_neg]; linarith
      _ ≤ 4 * δ := by nlinarith

theorem hySig_Y (σ : ℂ) (δ : ℝ) (hδ : 0 < δ) (h1 : δ/2 ≤ σ.im) (h2 : ‖σ‖ ≤ 4 * δ) :
    1 / (32 * δ) ≤ (-1/σ).im := by
  have hpos : 0 < σ.im := by linarith
  have hσ0 : σ ≠ 0 := by intro h; rw [h] at hpos; simp at hpos
  have hn : 0 < ‖σ‖ := norm_pos_iff.mpr hσ0
  have e : (-1/σ).im = σ.im / ‖σ‖^2 := by
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, Complex.normSq_eq_norm_sq]
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ‖σ‖^2 ≤ 16 * δ^2 := by nlinarith [norm_nonneg σ]
  nlinarith



/-! ## G: the boundary limit at α → π/4 (theta at the cusp + Cauchy estimates) -/

noncomputable def hyT (z : ℂ) : ℂ := Complex.exp (z/2) * jacobiTheta₂ 0 (I * Complex.exp (2*z))

lemma hyT_diffAt (z : ℂ) (hz : 0 < (I * Complex.exp (2*z)).im) : DifferentiableAt ℂ hyT z := by
  unfold hyT
  have hθ : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta₂ 0 (I * Complex.exp (2*z))) z := by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => I * Complex.exp (2*z)) z := by fun_prop
    exact (differentiableAt_jacobiTheta₂_snd 0 hz).comp z h1
  have := hθ
  fun_prop

lemma hyT_analytic : AnalyticOnNhd ℂ hyT hyS := by
  apply DifferentiableOn.analyticOnNhd _ hyS_open
  intro z hz
  exact (hyT_diffAt z (hy_im_pos z hz)).differentiableWithinAt

lemma hySig_im (z : ℂ) : (hySig z).im = (I * Complex.exp (2*z)).im := by
  simp [hySig]

lemma hyT_eq_sig (z : ℂ) : hyT z = Complex.exp (z/2) * jacobiTheta₂ (1/2) (hySig z) := by
  unfold hyT hySig
  rw [hy_theta_shift]

lemma hyK_split : hyK = fun z => (2 * Real.pi : ℂ) * hyT z - (2 * Real.pi : ℂ) * Complex.exp ((1/2:ℂ) * z)
    - (2 * Real.pi : ℂ) * Complex.exp ((-1/2:ℂ) * z) := by
  funext z
  unfold hyK hyT
  rw [show z/2 = (1/2:ℂ) * z by ring, show -((1/2:ℂ) * z) = (-1/2:ℂ) * z by ring]
  ring

lemma hy_iter_cmul (m : ℕ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) (hf : ContDiffAt ℂ m f z) :
    iteratedDeriv m (fun z => c * f z) z = c * iteratedDeriv m f z := by
  have : (fun z => c * f z) = c • f := by funext w; simp [smul_eq_mul]
  rw [this, iteratedDeriv_const_smul hf c, smul_eq_mul]

lemma hyK_iter (m : ℕ) (z : ℂ) (hz : z ∈ hyS) :
    iteratedDeriv m hyK z = (2 * Real.pi : ℂ) * iteratedDeriv m hyT z
      - (2 * Real.pi : ℂ) * ((1/2:ℂ)^m * Complex.exp ((1/2:ℂ) * z))
      - (2 * Real.pi : ℂ) * ((-1/2:ℂ)^m * Complex.exp ((-1/2:ℂ) * z)) := by
  have hT : ContDiffAt ℂ m hyT z := (hyT_analytic z hz).contDiffAt
  have hE1 : ContDiffAt ℂ m (fun z : ℂ => Complex.exp ((1/2:ℂ) * z)) z := by fun_prop
  have hE2 : ContDiffAt ℂ m (fun z : ℂ => Complex.exp ((-1/2:ℂ) * z)) z := by fun_prop
  have h1 : ContDiffAt ℂ m (fun z => (2 * Real.pi : ℂ) * hyT z) z := hT.const_smul (2 * Real.pi : ℂ)
  have h2 : ContDiffAt ℂ m (fun z => (2 * Real.pi : ℂ) * Complex.exp ((1/2:ℂ) * z)) z :=
    hE1.const_smul (2 * Real.pi : ℂ)
  have h3 : ContDiffAt ℂ m (fun z => (2 * Real.pi : ℂ) * Complex.exp ((-1/2:ℂ) * z)) z :=
    hE2.const_smul (2 * Real.pi : ℂ)
  have e : hyK = ((fun z => (2 * Real.pi : ℂ) * hyT z) - (fun z => (2 * Real.pi : ℂ) * Complex.exp ((1/2:ℂ) * z)))
      - (fun z => (2 * Real.pi : ℂ) * Complex.exp ((-1/2:ℂ) * z)) := by
    rw [hyK_split]; rfl
  have h12 : ContDiffAt ℂ m ((fun z => (2 * Real.pi : ℂ) * hyT z) - (fun z => (2 * Real.pi : ℂ) * Complex.exp ((1/2:ℂ) * z))) z := h1.sub h2
  rw [e, iteratedDeriv_sub h12 h3, iteratedDeriv_sub h1 h2,
    hy_iter_cmul _ _ _ _ hT, hy_iter_cmul _ _ _ _ hE1, hy_iter_cmul _ _ _ _ hE2,
    iteratedDeriv_cexp_const_mul, iteratedDeriv_cexp_const_mul]

lemma hyT_sphere (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/32) (z : ℂ)
    (hz : ‖z - I * ((Real.pi/4 - δ : ℝ) : ℂ)‖ ≤ δ/2) :
    0 < (I * Complex.exp (2*z)).im ∧
    ‖hyT z‖ ≤ Real.exp 1 * hyC * Real.exp (-(Real.pi/128) * (1/δ)) / (δ/2) := by
  set w := z - I * ((Real.pi/4 - δ : ℝ) : ℂ) with hw
  have hzw : z = I * ((Real.pi/4 - δ : ℝ) : ℂ) + w := by rw [hw]; ring
  obtain ⟨hIm, hN⟩ := hySig_bounds δ hδ hδ1 w hz
  rw [← hzw] at hIm hN
  have hY := hySig_Y (hySig z) δ hδ hIm hN
  have hpos : 0 < (hySig z).im := by linarith
  refine ⟨by rw [← hySig_im]; exact hpos, ?_⟩
  have hY1 : 1 ≤ (-1 / hySig z).im := by
    have : 1 ≤ 1 / (32 * δ) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hθ := hy_theta_half_gen (hySig z) hpos hY1
  rw [hyT_eq_sig, norm_mul]
  have hC0 : 0 ≤ hyC := tsum_nonneg (fun n => (Real.exp_pos _).le)
  have hexp : ‖Complex.exp (z/2)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have h1 : (z/2).re = z.re / 2 := by simp
    have h2 : z.re = w.re := by rw [hzw]; simp
    have h3 : w.re ≤ δ/2 := (Complex.re_le_norm w).trans hz
    rw [h1, h2]; linarith
  have hE : Real.exp (-(Real.pi/4) * (-1 / hySig z).im) ≤ Real.exp (-(Real.pi/128) * (1/δ)) := by
    apply Real.exp_le_exp.mpr
    have : (Real.pi/128) * (1/δ) = (Real.pi/4) * (1 / (32 * δ)) := by field_simp; ring
    nlinarith [Real.pi_pos]
  have hσn : δ/2 ≤ ‖-I * hySig z‖ := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact hIm.trans (Complex.im_le_norm _)
  have hd1 : δ/2 ≤ 1 := by linarith
  have hd0 : 0 < δ/2 := by positivity
  have hpow : δ/2 ≤ ‖-I * hySig z‖ ^ (1/2:ℝ) := by
    calc δ/2 = (δ/2) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (δ/2) ^ (1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by norm_num)
      _ ≤ ‖-I * hySig z‖ ^ (1/2:ℝ) := Real.rpow_le_rpow hd0.le hσn (by norm_num)
  have hθ' : ‖jacobiTheta₂ (1/2) (hySig z)‖ ≤ hyC * Real.exp (-(Real.pi/128) * (1/δ)) / (δ/2) := by
    refine hθ.trans ?_
    have hp : 0 < ‖-I * hySig z‖ ^ (1/2:ℝ) := lt_of_lt_of_le hd0 hpow
    rw [div_le_div_iff₀ hp hd0]
    have := mul_le_mul_of_nonneg_left hE hC0
    have hq : 0 ≤ hyC * Real.exp (-(Real.pi/128) * (1/δ)) := by positivity
    nlinarith
  calc ‖Complex.exp (z/2)‖ * ‖jacobiTheta₂ (1/2) (hySig z)‖
      ≤ Real.exp 1 * (hyC * Real.exp (-(Real.pi/128) * (1/δ)) / (δ/2)) :=
        mul_le_mul hexp hθ' (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp 1 * hyC * Real.exp (-(Real.pi/128) * (1/δ)) / (δ/2) := by ring

theorem hyT_cauchy (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/32) :
    ‖iteratedDeriv m hyT (I * ((Real.pi/4 - δ : ℝ) : ℂ))‖
      ≤ (m.factorial * Real.exp 1 * hyC * 2^(m+1)) * ((1/δ)^(m+1) * Real.exp (-(Real.pi/128) * (1/δ))) := by
  have hr : 0 < δ/2 := by positivity
  have hD : DiffContOnCl ℂ hyT (Metric.ball (I * ((Real.pi/4 - δ : ℝ) : ℂ)) (δ/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (hyT_diffAt z (hyT_sphere δ hδ hδ1 z hz).1).differentiableWithinAt
  have hS : ∀ z ∈ Metric.sphere (I * ((Real.pi/4 - δ : ℝ) : ℂ)) (δ/2),
      ‖hyT z‖ ≤ Real.exp 1 * hyC * Real.exp (-(Real.pi/128) * (1/δ)) / (δ/2) := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    exact (hyT_sphere δ hδ hδ1 z hz.le).2
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n := m) hr hD hS
  refine h.trans (le_of_eq ?_)
  have hδ0 : δ ≠ 0 := hδ.ne'
  field_simp
  have a1 : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ0
  have a2 : δ^m * δ⁻¹^m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hδ0, one_pow]
  have a3 : (1/2:ℝ)^m * 2^m = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(2 * hyC * (δ^m * δ⁻¹^m) * ((1/2:ℝ)^m * 2^m))) * a1
    + (-(2 * hyC * ((1/2:ℝ)^m * 2^m))) * a2 + (-(2 * hyC)) * a3

lemma hy_xpow_lim (k : ℕ) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun x : ℝ => x^k * Real.exp (-b * x)) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) b hb
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_natCast]

theorem hyT_lim (m : ℕ) :
    Tendsto (fun α : ℝ => iteratedDeriv m hyT (I * α)) (𝓝[<] (Real.pi/4)) (𝓝 0) := by
  have hδ : Tendsto (fun α : ℝ => Real.pi/4 - α) (𝓝[<] (Real.pi/4)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun α : ℝ => Real.pi/4 - α) (𝓝 (Real.pi/4)) (𝓝 (Real.pi/4 - Real.pi/4)) :=
        (continuous_const.sub continuous_id).tendsto _
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα
      simp only [mem_Ioi]; simp only [mem_Iio] at hα; linarith
  have hx : Tendsto (fun α : ℝ => 1 / (Real.pi/4 - α)) (𝓝[<] (Real.pi/4)) atTop := by
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero.comp hδ
  have hB := ((hy_xpow_lim (m+1) (Real.pi/128) (by positivity)).comp hx).const_mul
    ((m.factorial : ℝ) * Real.exp 1 * hyC * 2^(m+1))
  rw [mul_zero] at hB
  apply squeeze_zero_norm' _ hB
  have hev : ∀ᶠ α in 𝓝[<] (Real.pi/4), 0 < Real.pi/4 - α ∧ Real.pi/4 - α ≤ 1/32 := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1/32 := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0:ℝ) < 1/32 by norm_num)] with δ h0 h1
      exact ⟨h0, h1.2.le⟩
    exact hδ.eventually h1
  filter_upwards [hev] with α ⟨h0, h1⟩
  have e : (I * (α:ℂ)) = I * ((Real.pi/4 - (Real.pi/4 - α) : ℝ) : ℂ) := by
    congr 2; push_cast; ring
  rw [e]
  exact hyT_cauchy m _ h0 h1



/-! ## H: Hardy's boundary limit, and Hardy's theorem -/

theorem hy_limit (n : ℕ) :
    Tendsto (fun α => ∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t))
      (𝓝[<] (Real.pi/4)) (𝓝 ((-1)^(n+1) * (2 * Real.pi * Real.cos (Real.pi/8) / 4^n))) := by
  set F : ℝ → ℂ := fun α => (-1:ℂ)^n / 2 * ((2 * Real.pi : ℂ) * iteratedDeriv (2*n) hyT (I * α)
      - (2 * Real.pi : ℂ) * ((1/2:ℂ)^(2*n) * Complex.exp ((1/2:ℂ) * (I * α)))
      - (2 * Real.pi : ℂ) * ((-1/2:ℂ)^(2*n) * Complex.exp ((-1/2:ℂ) * (I * α)))) with hF
  have hev : ∀ᶠ α in 𝓝[<] (Real.pi/4),
      ((∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t) : ℝ) : ℂ) = F α := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < Real.pi/4 by positivity)] with α hα
    have hz : I * (α:ℂ) ∈ hyS := by
      simp [hyS, abs_of_pos hα.1]; exact hα.2
    rw [hy_moment_eq n α hα.1.le hα.2, hyK_iter (2*n) _ hz]
  have hc1 : Continuous (fun α : ℝ => Complex.exp ((1/2:ℂ) * (I * α))) := by fun_prop
  have hc2 : Continuous (fun α : ℝ => Complex.exp ((-1/2:ℂ) * (I * α))) := by fun_prop
  have hT := hyT_lim (2*n)
  have hFlim : Tendsto F (𝓝[<] (Real.pi/4)) (𝓝 ((-1:ℂ)^n / 2 * ((2 * Real.pi : ℂ) * 0
      - (2 * Real.pi : ℂ) * ((1/2:ℂ)^(2*n) * Complex.exp ((1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ))))
      - (2 * Real.pi : ℂ) * ((-1/2:ℂ)^(2*n) * Complex.exp ((-1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ))))))) := by
    have t1 := (hc1.tendsto (Real.pi/4)).mono_left (nhdsWithin_le_nhds (s := Iio (Real.pi/4)))
    have t2 := (hc2.tendsto (Real.pi/4)).mono_left (nhdsWithin_le_nhds (s := Iio (Real.pi/4)))
    exact (((hT.const_mul _).sub ((t1.const_mul _).const_mul _)).sub
      ((t2.const_mul _).const_mul _)).const_mul _
  have hL : (-1:ℂ)^n / 2 * ((2 * Real.pi : ℂ) * 0
      - (2 * Real.pi : ℂ) * ((1/2:ℂ)^(2*n) * Complex.exp ((1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ))))
      - (2 * Real.pi : ℂ) * ((-1/2:ℂ)^(2*n) * Complex.exp ((-1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ)))))
      = (((-1)^(n+1) * (2 * Real.pi * Real.cos (Real.pi/8) / 4^n) : ℝ) : ℂ) := by
    have hcos : 2 * Complex.cos ((Real.pi/8 : ℝ) : ℂ)
        = Complex.exp ((1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ)))
          + Complex.exp ((-1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ))) := by
      rw [Complex.two_cos]
      congr 2 <;> push_cast <;> ring
    have hp1 : (1/2:ℂ)^(2*n) = (1/4:ℂ)^n := by rw [pow_mul]; norm_num
    have hp2 : (-1/2:ℂ)^(2*n) = (1/4:ℂ)^n := by rw [pow_mul]; norm_num
    have h4 : ((4:ℝ)^n : ℂ) * (1/4:ℂ)^n = 1 := by
      push_cast; rw [← mul_pow]; norm_num
    rw [hp1, hp2]
    rw [← Complex.ofReal_cos] at hcos
    generalize Complex.exp ((1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ))) = E1 at hcos ⊢
    generalize Complex.exp ((-1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ))) = E2 at hcos ⊢
    generalize hCdef : Real.cos (Real.pi/8) = C at hcos ⊢
    push_cast
    rw [div_eq_mul_one_div (2 * (Real.pi:ℂ) * (C:ℂ)) ((4:ℂ)^n), ← one_div_pow]
    linear_combination ((-1:ℂ)^n * (Real.pi:ℂ) * (1/4:ℂ)^n) * hcos
  rw [hL] at hFlim
  have hC : Tendsto (fun α => ((∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t) : ℝ) : ℂ))
      (𝓝[<] (Real.pi/4)) (𝓝 (((-1)^(n+1) * (2 * Real.pi * Real.cos (Real.pi/8) / 4^n) : ℝ) : ℂ)) :=
    hFlim.congr' (EventuallyEq.symm hev)
  have hre := (Complex.continuous_re.tendsto _).comp hC
  rw [Complex.ofReal_re] at hre
  exact hre.congr (fun α => Complex.ofReal_re _)

theorem hy_hardy_limit_input : HardyLimitInputC := by
  intro n
  refine ⟨2 * Real.pi * Real.cos (Real.pi/8) / 4^n, ?_, hy_limit n⟩
  have : 0 < Real.cos (Real.pi/8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  positivity

/-- HARDY'S THEOREM (1914), unconditional: infinitely many zeros of ζ on the critical line. -/
theorem hy_full_shot_5 : Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} :=
  hardy_of_limitC hy_hardy_limit_input

#print axioms hy_limit
#print axioms hy_hardy_limit_input
#print axioms hy_full_shot_5
