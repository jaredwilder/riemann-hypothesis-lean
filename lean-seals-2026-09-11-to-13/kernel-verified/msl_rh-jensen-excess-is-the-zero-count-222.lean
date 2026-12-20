import Mathlib

set_option autoImplicit false

theorem msl_rh_jensen_excess_is_the_zero_count_222 {R : ℝ} {c : ℂ} {f : ℂ → ℂ} (hR : R ≠ 0) (hf : AnalyticOnNhd ℂ f (Metric.closedBall c |R|)) (hfc : f c ≠ 0) : Real.circleAverage (Real.log ‖f ·‖) c R - Real.log ‖f c‖ = ∑ᶠ u, (MeromorphicOn.divisor f (Metric.closedBall c |R|) u : ℝ) * Real.log (R * ‖c - u‖⁻¹) + (MeromorphicOn.divisor f (Metric.closedBall c |R|) c : ℝ) * Real.log R := by
  have hmero : MeromorphicOn f (Metric.closedBall c |R|) := hf.meromorphicOn
  have hj := hmero.circleAverage_log_norm hR
  have hc0 : Metric.closedBall c |R| ∈ nhds c ∨ True := Or.inr trivial
  have htc : meromorphicTrailingCoeffAt f c = f c := by
    have hac : AnalyticAt ℂ f c := hf c (by simp)
    exact hac.meromorphicTrailingCoeffAt_of_ne_zero hfc
  rw [hj, htc]
  ring
