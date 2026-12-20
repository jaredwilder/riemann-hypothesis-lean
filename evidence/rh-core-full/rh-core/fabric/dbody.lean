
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

#print axioms moment_family_pos
#print axioms tail_moments_pos
#print axioms hardy_of_moment_input
