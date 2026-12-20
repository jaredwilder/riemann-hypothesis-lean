import Mathlib

set_option autoImplicit false

theorem msl_rh_jensen_terms_are_nonnegative_223e {R : ℝ} {c u : ℂ} {f : ℂ → ℂ} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.closedBall c |R|)) (hu : u ∈ Metric.closedBall c |R|) : 0 ≤ (MeromorphicOn.divisor f (Metric.closedBall c |R|) u : ℝ) * Real.log (R * ‖c - u‖⁻¹) := by
  have hdiv : 0 ≤ MeromorphicOn.divisor f (Metric.closedBall c |R|) u := by
    have hall := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf
    exact hall u
  have hd : ‖c - u‖ ≤ R := by
    have : dist u c ≤ |R| := by simpa using hu
    rw [abs_of_pos hR] at this
    rw [norm_sub_rev]
    simpa [dist_eq_norm] using this
  have hlog : 0 ≤ Real.log (R * ‖c - u‖⁻¹) := by
    rcases eq_or_lt_of_le (norm_nonneg (c - u)) with h0 | h0
    · simp [← h0]
    · refine Real.log_nonneg ?_
      rw [le_mul_inv_iff₀ h0]
      simpa using hd
  exact mul_nonneg (by exact_mod_cast hdiv) hlog
