import Mathlib
open MeasureTheory Set

theorem moment_eventually_pos (f : ℝ → ℝ) (hf : Continuous f) (T : ℝ) (hT : 0 ≤ T)
    (hpos : ∀ t, T ≤ t → 0 ≤ f t) (t0 : ℝ) (ht0 : T < t0) (hf0 : 0 < f t0)
    (hint : ∀ n : ℕ, IntegrableOn (fun t => t^(2*n) * f t) (Ioi 0)) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < ∫ t in Ioi 0, t^(2*n) * f t := by
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ > 0, ∀ t, |t - t0| < δ → f t0 / 2 < f t := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hf t0 (f t0 / 2) (by linarith)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have := h t (by rwa [Real.dist_eq])
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  set η := min (δ/2) ((t0 - T)/2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηδ : η ≤ δ/2 := min_le_left _ _
  have hηT : η ≤ (t0-T)/2 := min_le_right _ _
  set s := t0 - η with hs
  have hsT : T < s := by linarith
  obtain ⟨K, hK⟩ : ∃ K, ∀ t ∈ Icc 0 T, ‖f t‖ ≤ K :=
    isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hT⟩)
  set c := f t0 / 2 * η with hc
  have hc0 : 0 < c := by positivity
  -- lower bound for each n
  have key : ∀ n : ℕ, s^(2*n) * c - T^(2*n) * (K * T) ≤ ∫ t in Ioi 0, t^(2*n) * f t := by
    intro n
    have hsplit : ∫ t in Ioi 0, t^(2*n) * f t
        = (∫ t in Ioc 0 T, t^(2*n) * f t) + ∫ t in Ioi T, t^(2*n) * f t := by
      rw [← Ioc_union_Ioi_eq_Ioi hT]
      exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((hint n).mono_set Ioc_subset_Ioi_self) ((hint n).mono_set (Ioi_subset_Ioi hT))
    have h1 : -(T^(2*n) * (K * T)) ≤ ∫ t in Ioc 0 T, t^(2*n) * f t := by
      have hb : ‖∫ t in Ioc 0 T, t^(2*n) * f t‖ ≤ T^(2*n) * K * (volume (Ioc 0 T)).toReal := by
        apply norm_setIntegral_le_of_norm_le_const (by simp)
        intro t ht
        rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos ht.1]
        exact mul_le_mul (pow_le_pow_left₀ ht.1.le ht.2 _) (hK t ⟨ht.1.le, ht.2⟩)
          (norm_nonneg _) (by positivity)
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), sub_zero] at hb
      have := neg_abs_le (∫ t in Ioc 0 T, t^(2*n) * f t)
      rw [← Real.norm_eq_abs] at this
      nlinarith
    have h2 : s^(2*n) * c ≤ ∫ t in Ioi T, t^(2*n) * f t := by
      have hsub : Icc s t0 ⊆ Ioi T := fun t ht => lt_of_lt_of_le hsT ht.1
      have hm : ∫ t in Icc s t0, t^(2*n) * f t ≤ ∫ t in Ioi T, t^(2*n) * f t := by
        apply setIntegral_mono_set ((hint n).mono_set (Ioi_subset_Ioi hT))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (pow_nonneg (hT.trans ht.le) _) (hpos t ht.le)
        · exact Filter.Eventually.of_forall hsub
      have hl : ∫ t in Icc s t0, s^(2*n) * (f t0 / 2) ≤ ∫ t in Icc s t0, t^(2*n) * f t := by
        apply setIntegral_mono_on (continuous_const.integrableOn_Icc) ((hint n).mono_set
          (fun t ht => lt_of_le_of_lt hT (lt_of_lt_of_le hsT ht.1))) measurableSet_Icc
        intro t ht
        have hs0 : 0 ≤ s := by linarith
        have hft : f t0 / 2 < f t := hδf t (by
          rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
        exact mul_le_mul (pow_le_pow_left₀ hs0 ht.1 _) hft.le (by linarith) (pow_nonneg (by linarith [ht.1]) _)
      have hv : ∫ t in Icc s t0, s^(2*n) * (f t0 / 2) = s^(2*n) * c := by
        rw [setIntegral_const, smul_eq_mul]
        have hvol : volume.real (Icc s t0) = η := by
          rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
          simp [hs]
        rw [hvol, hc]; ring
      linarith
    rw [hsplit]; linarith
  -- s^(2n) c eventually beats T^(2n) K T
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
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hk := key n
  have hsn : 0 < s^(2*n) := by positivity
  rw [div_pow, div_lt_div_iff₀ hsn (by positivity)] at h
  nlinarith [mul_nonneg hK0 hT, pow_nonneg hT (2*n)]

#print axioms moment_eventually_pos
