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

theorem core_zeros_away_from_one (T : ℝ) :
    ∃ δ > 0, ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im → s.im ≤ T → riemannZeta s = 0 → s.re < 1 - δ := by
  obtain ⟨δ, hδ, h⟩ := zeta_zero_free_band T
  refine ⟨δ, hδ, fun s _ _ h3 h4 hz => ?_⟩
  by_contra hc
  push_neg at hc
  exact h s (by rw [abs_of_pos h3]; exact h4) hc hz

/-- THE CORE BOX: below any height T, every zero of zeta in the open quarter strip lies in the closed box
    [1/2, 1-δ] × [ε, T] for explicit-existence δ, ε > 0 - a finite set, strictly inside, off both proven edges. -/
theorem core_box (T : ℝ) :
    ∃ δ > 0, ∃ ε > 0, ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im → s.im ≤ T → riemannZeta s = 0 →
      s.re < 1 - δ ∧ ε ≤ s.im := by
  obtain ⟨δ, hδ, hA⟩ := core_zeros_away_from_one T
  obtain ⟨ε, hε, hB⟩ := core_zeros_above_axis T
  exact ⟨δ, hδ, ε, hε, fun s h1 h2 h3 h4 h5 => ⟨hA s h1 h2 h3 h4 h5, hB s h1 h2 h3 h4 h5⟩⟩


open Filter Topology in
/-- Below any height T, every core zero sits at least η(T) to the right of the critical line. -/
theorem core_zeros_off_line (T : ℝ) :
    ∃ η > 0, ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im → s.im ≤ T → riemannZeta s = 0 → 1/2 + η ≤ s.re := by
  set S := {s : ℂ | 1/2 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0}
  have hS : S.Finite := core_zeros_finite T
  have hev : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ z ∈ S, 1/2 + η < z.re := by
    rw [hS.eventually_all]
    intro z hz
    have : 0 < z.re - 1/2 := by linarith [hz.1]
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds this)] with η hη
    linarith
  obtain ⟨η, hη, hηpos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨η, hηpos, fun s h1 h2 h3 h4 h5 => (hη s ⟨h1, h2, h3, h4, h5⟩).le⟩

/-- THE COMPACT CORE: below any height T, every core zero lies in a closed box strictly inside the open
    quarter strip, [1/2+η, 1-δ] × [ε, T], off all three proven sides and off the critical line. -/
theorem core_compact_box (T : ℝ) :
    ∃ η > 0, ∃ δ > 0, ∃ ε > 0, ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im → s.im ≤ T → riemannZeta s = 0 →
      1/2 + η ≤ s.re ∧ s.re < 1 - δ ∧ ε ≤ s.im := by
  obtain ⟨η, hη, hL⟩ := core_zeros_off_line T
  obtain ⟨δ, hδ, ε, hε, hB⟩ := core_box T
  exact ⟨η, hη, δ, hδ, ε, hε, fun s h1 h2 h3 h4 h5 =>
    ⟨hL s h1 h2 h3 h4 h5, (hB s h1 h2 h3 h4 h5).1, (hB s h1 h2 h3 h4 h5).2⟩⟩


/-- THE FLOOR: one fixed strip along the bottom of the core, at EVERY height scale, holds no zeta zero. -/
theorem core_floor_zero_free :
    ∃ ε > 0, ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im → s.im < ε → riemannZeta s ≠ 0 := by
  obtain ⟨δ, -, ε, hε, hB⟩ := core_box 1
  refine ⟨min ε 1, lt_min hε one_pos, fun s h1 h2 h3 h4 hz => ?_⟩
  have h4' : s.im ≤ 1 := (h4.trans_le (min_le_right _ _)).le
  have := (hB s h1 h2 h3 h4' hz).2
  linarith [min_le_left ε 1]

#print axioms core_floor_zero_free
