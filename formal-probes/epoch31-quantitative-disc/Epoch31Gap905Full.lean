import Mathlib

set_option autoImplicit false

private theorem jensen_term_nonnegative {R : ℝ} {c u : ℂ} {f : ℂ → ℂ}
    (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c |R|))
    (hu : u ∈ Metric.closedBall c |R|) :
    0 ≤ (MeromorphicOn.divisor f (Metric.closedBall c |R|) u : ℝ) *
      Real.log (R * ‖c - u‖⁻¹) := by
  have hdiv : 0 ≤ MeromorphicOn.divisor f (Metric.closedBall c |R|) u := by
    have hall := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf
    exact hall u
  have hd : ‖c - u‖ ≤ R := by
    have hdist : dist u c ≤ |R| := by simpa using hu
    rw [abs_of_pos hR] at hdist
    rw [norm_sub_rev]
    simpa [dist_eq_norm] using hdist
  have hlog : 0 ≤ Real.log (R * ‖c - u‖⁻¹) := by
    rcases eq_or_lt_of_le (norm_nonneg (c - u)) with h0 | h0
    · simp [← h0]
    · refine Real.log_nonneg ?_
      rw [le_mul_inv_iff₀ h0]
      simpa using hd
  exact mul_nonneg (by exact_mod_cast hdiv) hlog

private theorem positive_term_at_interior_zero {R : ℝ} {c w : ℂ} {f : ℂ → ℂ}
    (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c |R|))
    (hfc : f c ≠ 0)
    (hw : w ∈ Metric.ball c R)
    (hwz : f w = 0) :
    0 < (MeromorphicOn.divisor f (Metric.closedBall c |R|) w : ℝ) *
      Real.log (R * ‖c - w‖⁻¹) := by
  have hmemcb : w ∈ Metric.closedBall c |R| := by
    rw [abs_of_pos hR]
    exact Metric.ball_subset_closedBall hw
  have hfw : AnalyticAt ℂ f w := hf w hmemcb
  have hwc : w ≠ c := by
    intro h
    apply hfc
    simpa [h] using hwz
  have hcw : c ≠ w := hwc.symm
  have hnormpos : 0 < ‖c - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcw)
  have hlt : ‖c - w‖ < R := by
    rw [norm_sub_rev]
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hlogpos : 0 < Real.log (R * ‖c - w‖⁻¹) := by
    refine Real.log_pos ?_
    rw [lt_mul_inv_iff₀ hnormpos]
    simpa using hlt
  have hord0 : analyticOrderAt f w ≠ 0 := hfw.analyticOrderAt_ne_zero.mpr hwz
  have hordtop : analyticOrderAt f w ≠ ⊤ := by
    intro htop
    have hz0 : ∀ᶠ z in nhds w, f z = 0 := analyticOrderAt_eq_top.mp htop
    have hz : f =ᶠ[nhds w] (0 : ℂ → ℂ) := by
      filter_upwards [hz0] with z hz0z
      simpa using hz0z
    have heq : Set.EqOn f 0 (Metric.closedBall c |R|) :=
      hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_closedBall c |R|).isPreconnected hmemcb hz
    have hc0 : f c = 0 := heq (by simp)
    exact hfc hc0
  lift analyticOrderAt f w to ℕ using hordtop with n hn
  have hn0 : n ≠ 0 := by
    intro hnzero
    apply hord0
    simpa [hnzero] using hn
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hdivpos : 0 < MeromorphicOn.divisor f (Metric.closedBall c |R|) w := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hmemcb, ← hn]
    simpa using (show (0 : ℤ) < (n : ℤ) by exact_mod_cast hnpos)
  exact mul_pos (by exact_mod_cast hdivpos) hlogpos

theorem epoch31_gap905_positive_excess_of_interior_zero
    {R : ℝ} {c w : ℂ} {f : ℂ → ℂ}
    (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c |R|))
    (hfc : f c ≠ 0)
    (hw : w ∈ Metric.ball c R)
    (hwz : f w = 0) :
    0 < Real.circleAverage (Real.log ‖f ·‖) c R - Real.log ‖f c‖ := by
  let U : Set ℂ := Metric.closedBall c |R|
  let term : ℂ → ℝ := fun u =>
    (MeromorphicOn.divisor f U u : ℝ) * Real.log (R * ‖c - u‖⁻¹)
  have hnonneg : ∀ u, 0 ≤ term u := by
    intro u
    by_cases hu : u ∈ U
    · simpa [term, U] using jensen_term_nonnegative hR hf (by simpa [U] using hu)
    · have hdivzero : MeromorphicOn.divisor f U u = 0 := by
        rw [MeromorphicOn.divisor_def]
        simp [hu]
      simp [term, hdivzero]
  have htermpos : 0 < term w := by
    simpa [term, U] using positive_term_at_interior_zero hR hf hfc hw hwz
  have hdivfin : (MeromorphicOn.divisor f U).support.Finite := by
    exact (MeromorphicOn.divisor f U).finiteSupport
      (by simpa [U] using (isCompact_closedBall c |R|))
  have htermfin : Function.support term |>.Finite := by
    refine hdivfin.subset ?_
    intro u huterm
    rw [Function.mem_support] at huterm ⊢
    intro hdivzero
    apply huterm
    simp [term, hdivzero]
  have hsumpos : 0 < ∑ᶠ u, term u :=
    finsum_pos hnonneg ⟨w, htermpos⟩ htermfin
  have hj := hf.circleAverage_log_norm (ne_of_gt hR) hfc
  rw [hj]
  simpa [term, U] using hsumpos
