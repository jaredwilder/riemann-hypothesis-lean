import Mathlib

set_option autoImplicit false

theorem epoch31_zero_forces_positive_jensen_term {R : ℝ} {c w : ℂ} {f : ℂ → ℂ}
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
  have hord0 : analyticOrderAt f w ≠ 0 :=
    hfw.analyticOrderAt_ne_zero.mpr hwz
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
