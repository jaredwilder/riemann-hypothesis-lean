import Mathlib

open scoped Real

/-- In every bounded window of the critical strip there are only finitely many zeta zeros. -/
theorem rh_strip_window_finite (T : ℝ) :
    ({s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} ∩ riemannZetaZeros).Finite := by
  apply IsCompact.inter_riemannZetaZeros_finite
  have hb : Bornology.IsBounded {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1 + |T|, fun s hs => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨h0, h1, h2⟩ := hs
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ 1 + |T| := by
        have : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
        have : |s.im| ≤ |T| := le_trans h2 (le_abs_self T)
        linarith
  have hc : IsClosed {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} := by
    refine IsClosed.inter (isClosed_le continuous_const Complex.continuous_re) ?_
    refine IsClosed.inter (isClosed_le Complex.continuous_re continuous_const) ?_
    exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
  exact Metric.isCompact_of_isClosed_isBounded hc hb

#print axioms rh_strip_window_finite
