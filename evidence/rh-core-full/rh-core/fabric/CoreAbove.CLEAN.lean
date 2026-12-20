import Mathlib

/-- Below any height, the core Q = {1/2 < re < 1, 0 < im} holds only finitely many zeta zeros. -/
theorem core_zeros_finite (T : ℝ) :
    {s : ℂ | 1/2 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0}.Finite := by
  set K : Set ℂ := {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ |T|} with hK
  have hZ : (K ∩ riemannZetaZeros).Finite := by
    apply IsCompact.inter_riemannZetaZeros_finite
    have hb : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1 + |T|, fun s hs => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨h0, h1, h2⟩ := hs
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ 1 + |T| := by
          have : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
          linarith
    have hc : IsClosed K := by
      refine IsClosed.inter (isClosed_le continuous_const Complex.continuous_re) ?_
      refine IsClosed.inter (isClosed_le Complex.continuous_re continuous_const) ?_
      exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    exact Metric.isCompact_of_isClosed_isBounded hc hb
  refine hZ.subset ?_
  rintro s ⟨h1, h2, h3, h4, h5⟩
  refine ⟨⟨by linarith, h2.le, ?_⟩, h5⟩
  rw [abs_of_pos h3]
  exact h4.trans (le_abs_self T)


open Filter Topology in
/-- Below any height T, every core zero sits at least ε(T) above the real axis. -/
theorem core_zeros_above_axis (T : ℝ) :
    ∃ ε > 0, ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im → s.im ≤ T → riemannZeta s = 0 → ε ≤ s.im := by
  set S := {s : ℂ | 1/2 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0}
  have hS : S.Finite := core_zeros_finite T
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z ∈ S, ε < z.im := by
    rw [hS.eventually_all]
    intro z hz
    exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hz.2.2.1))
  obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨ε, hεpos, fun s h1 h2 h3 h4 h5 => (hε s ⟨h1, h2, h3, h4, h5⟩).le⟩

#print axioms core_zeros_above_axis
