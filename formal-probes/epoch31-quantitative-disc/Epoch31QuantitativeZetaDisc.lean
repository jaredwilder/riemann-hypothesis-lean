import Mathlib

set_option autoImplicit false

theorem epoch31_quantitative_riemannZeta_disc_witness {R a : ℝ} {c : ℂ}
    (hR : 0 < R) (ha : R < a) (ha2 : a + R < 1/2)
    (hc : c.re = 1/2 + a)
    (h : Real.circleAverage (Real.log ‖riemannZeta ·‖) c R ≠
      Real.log ‖riemannZeta c‖) :
    ∃ z : ℂ,
      riemannZeta z = 0 ∧
      0 < z.re ∧ z.re < 1 ∧
      a - R ≤ z.re - 1/2 ∧ z.re - 1/2 ≤ a + R := by
  have hstrip : ∀ u ∈ Metric.closedBall c |R|, 0 < u.re ∧ u.re < 1 := by
    intro u hu
    have hdist : ‖u - c‖ ≤ |R| := by
      simpa [Complex.dist_eq, dist_eq_norm] using hu
    have hle : |(u - c).re| ≤ R := by
      rw [← abs_of_pos hR]
      exact le_trans (Complex.abs_re_le_norm (u - c)) hdist
    rw [Complex.sub_re, hc] at hle
    obtain ⟨hlo, hhi⟩ := abs_le.mp hle
    exact ⟨by linarith, by linarith⟩
  have h1 : ∀ u ∈ Metric.closedBall c |R|, u ≠ 1 := by
    intro u hu hh
    have := (hstrip u hu).2
    rw [hh] at this
    simp at this
  have hf : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c |R|) := by
    intro u hu
    exact analyticOn_riemannZeta u (by simpa using h1 u hu)
  have hex : ∃ u ∈ Metric.closedBall c |R|, riemannZeta u = 0 := by
    by_contra hcon
    push_neg at hcon
    exact h (hf.circleAverage_log_norm_of_ne_zero hcon)
  obtain ⟨u, hu, hzero⟩ := hex
  have hdist : ‖u - c‖ ≤ |R| := by
    simpa [Complex.dist_eq, dist_eq_norm] using hu
  have hle : |(u - c).re| ≤ R := by
    rw [← abs_of_pos hR]
    exact le_trans (Complex.abs_re_le_norm (u - c)) hdist
  rw [Complex.sub_re, hc] at hle
  obtain ⟨hlo, hhi⟩ := abs_le.mp hle
  refine ⟨u, hzero, (hstrip u hu).1, (hstrip u hu).2, ?_, ?_⟩
  · linarith
  · linarith
