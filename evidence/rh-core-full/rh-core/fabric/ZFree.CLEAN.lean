import Mathlib

lemma zf_aux_max (F : Finset ℂ) (h : ∀ z ∈ F, z.re < 1) :
    ∃ c : ℝ, c < 1 ∧ ∀ z ∈ F, z.re ≤ c := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by norm_num, by simp⟩
  · obtain ⟨z, hz, hmax⟩ := F.exists_max_image (fun z : ℂ => z.re) hne
    exact ⟨z.re, h z hz, fun w hw => hmax w hw⟩

theorem zeta_zero_free_near_one_bounded (T : ℝ) :
    ∃ δ > 0, ∀ s : ℂ, 1 - δ < s.re → |s.im| ≤ T → s ≠ 1 → riemannZeta s ≠ 0 := by
  set K : Set ℂ := ({s : ℂ | 1/2 ≤ s.re} ∩ {s : ℂ | s.re ≤ 1}) ∩ {s : ℂ | |s.im| ≤ T} with hKdef
  have hKc : IsClosed K :=
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hKb : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨1 + |T|, fun s hs => ?_⟩
    rw [hKdef] at hs
    obtain ⟨⟨ha, hb⟩, hc⟩ := hs
    rw [mem_closedBall_zero_iff]
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    have ha' : (1/2:ℝ) ≤ s.re := ha
    have hb' : s.re ≤ 1 := hb
    have hc' : |s.im| ≤ T := hc
    have hre : |s.re| ≤ 1 := abs_le.2 ⟨by linarith, hb'⟩
    have him : |s.im| ≤ |T| := le_trans hc' (le_abs_self T)
    linarith
  have hKK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc hKb
  have hfin : ((K ∩ riemannZetaZeros) \ {1}).Finite :=
    (hKK.inter_riemannZetaZeros_finite).diff
  have hlt : ∀ z ∈ hfin.toFinset, z.re < 1 := by
    intro z hz
    rw [Set.Finite.mem_toFinset] at hz
    obtain ⟨⟨_, hzZ⟩, _⟩ := hz
    by_contra hcon
    push Not at hcon
    exact (riemannZeta_ne_zero_of_one_le_re hcon) (mem_riemannZetaZeros.1 hzZ)
  obtain ⟨c, hc1, hcle⟩ := zf_aux_max hfin.toFinset hlt
  refine ⟨min (1/2) (1 - c), lt_min (by norm_num) (by linarith), ?_⟩
  intro s hs hT hs1 hzero
  by_cases hre : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hre hzero
  · push Not at hre
    have hge : (1/2 : ℝ) ≤ s.re := by
      have := min_le_left (1/2 : ℝ) (1 - c)
      linarith
    have hmem : s ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨⟨⟨⟨hge, hre.le⟩, hT⟩, mem_riemannZetaZeros.2 hzero⟩, hs1⟩
    have hsc := hcle s hmem
    have hmin := min_le_right (1/2 : ℝ) (1 - c)
    linarith

#print axioms zf_aux_max
#print axioms zeta_zero_free_near_one_bounded
