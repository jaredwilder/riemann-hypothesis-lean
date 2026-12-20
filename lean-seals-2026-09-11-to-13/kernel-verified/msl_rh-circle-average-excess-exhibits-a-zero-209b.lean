import Mathlib

set_option autoImplicit false

theorem msl_rh_circle_average_excess_exhibits_a_zero_209b {R : ℝ} {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.closedBall c |R|)) (h : Real.circleAverage (Real.log ‖f ·‖) c R ≠ Real.log ‖f c‖) : ∃ u ∈ Metric.closedBall c |R|, f u = 0 := by
  by_contra hcon
  push_neg at hcon
  exact h (hf.circleAverage_log_norm_of_ne_zero hcon)
