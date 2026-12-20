import Mathlib

set_option autoImplicit false

theorem msl_rh_disc_detector_on_the_completed_zeta_214b {R : ℝ} {c : ℂ} (h0 : ∀ u ∈ Metric.closedBall c |R|, u ≠ 0) (h1 : ∀ u ∈ Metric.closedBall c |R|, u ≠ 1) (h : Real.circleAverage (Real.log ‖completedRiemannZeta ·‖) c R ≠ Real.log ‖completedRiemannZeta c‖) : ∃ u ∈ Metric.closedBall c |R|, completedRiemannZeta u = 0 := by
  have hf : AnalyticOnNhd ℂ completedRiemannZeta (Metric.closedBall c |R|) := by
    intro u hu
    have hd : DifferentiableAt ℂ completedRiemannZeta u :=
      differentiableAt_completedZeta (h0 u hu) (h1 u hu)
    exact DifferentiableAt.analyticAt hd
  by_contra hcon
  push_neg at hcon
  exact h (hf.circleAverage_log_norm_of_ne_zero hcon)
