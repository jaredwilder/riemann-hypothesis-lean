import Mathlib

open Filter Topology

theorem zeta_zero_free_band (T : ℝ) :
    ∃ δ > 0, ∀ s : ℂ, |s.im| ≤ T → 1 - δ ≤ s.re → riemannZeta s ≠ 0 := by
  set K : Set ℂ := {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} with hK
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
          have : |s.im| ≤ |T| := le_trans h2 (le_abs_self T)
          linarith
    have hc : IsClosed K := by
      refine IsClosed.inter (isClosed_le continuous_const Complex.continuous_re) ?_
      refine IsClosed.inter (isClosed_le Complex.continuous_re continuous_const) ?_
      exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    exact Metric.isCompact_of_isClosed_isBounded hc hb
  have hev : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z ∈ K ∩ riemannZetaZeros, z.re < 1 - δ := by
    rw [hZ.eventually_all]
    intro z hz
    have hz1 : z.re < 1 := by
      by_contra h
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz.2
    have : ∀ᶠ δ in 𝓝 (0:ℝ), δ < 1 - z.re := gt_mem_nhds (by linarith)
    filter_upwards [nhdsWithin_le_nhds this] with δ hδ
    linarith
  have hev2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  obtain ⟨δ, ⟨hδ, hδ1⟩, hpos⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  refine ⟨δ, hpos, fun s hs hre hzero => ?_⟩
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hzero
  · have hmem : s ∈ K ∩ riemannZetaZeros := by
      refine ⟨⟨?_, le_of_lt (not_le.mp h1), hs⟩, hzero⟩
      have : (0:ℝ) < δ := hpos
      linarith
    have := hδ s hmem
    linarith

#print axioms zeta_zero_free_band
