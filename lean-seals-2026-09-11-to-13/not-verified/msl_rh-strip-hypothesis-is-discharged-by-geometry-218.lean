import Mathlib

set_option autoImplicit false

theorem msl_rh_strip_hypothesis_is_discharged_by_geometry_218 {R a : ℝ} {c : ℂ} (hR : 0 < R) (ha : R < a) (ha2 : a < 1/2) (hc : c.re = 1/2 + a) : ∀ u ∈ Metric.closedBall c |R|, 0 < u.re ∧ u.re < 1 := by
  intro u hu
  have hdist : ‖u - c‖ ≤ |R| := by
    simpa [Complex.dist_eq, dist_eq_norm] using hu
  have hle : |(u - c).re| ≤ R := by
    rw [← abs_of_pos hR]
    exact le_trans (Complex.abs_re_le_norm (u - c)) hdist
  rw [Complex.sub_re, hc] at hle
  have h2 := abs_le.mp hle
  constructor
  · linarith [h2.1, h2.2]
  · linarith [h2.1, h2.2]
