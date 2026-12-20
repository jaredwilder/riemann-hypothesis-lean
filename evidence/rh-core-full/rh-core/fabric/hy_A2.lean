import Mathlib

open HurwitzZeta Asymptotics Filter Topology Set

/-- Riemann's strip kernel: θ(ix) - 1 - x^{-1/2}  (= 2ψ(x) - x^{-1/2}). -/
noncomputable def hyH (x : ℝ) : ℂ :=
  (((evenKernel 0 x : ℝ) : ℂ) - 1) - ((x ^ (-(1/2:ℝ)) : ℝ) : ℂ)

lemma hyA_top (r : ℝ) :
    (fun x : ℝ => ((evenKernel 0 x : ℝ) : ℂ) - 1) =O[atTop] (fun x : ℝ => x ^ r) := by
  have := (hurwitzEvenFEPair 0).hf_top r
  simpa [hurwitzEvenFEPair] using this

lemma hy_ofReal_rpow_isBigO (l : Filter ℝ) (r : ℝ) :
    (fun x : ℝ => ((x ^ r : ℝ) : ℂ)) =O[l] (fun x : ℝ => x ^ r) :=
  IsBigO.of_bound 1 (Eventually.of_forall fun x => by simp)

lemma hyH_top : hyH =O[atTop] (fun x : ℝ => x ^ (-(1/2:ℝ))) := by
  have h1 := hyA_top (-(1/2:ℝ))
  have h2 := hy_ofReal_rpow_isBigO atTop (-(1/2:ℝ))
  exact h1.sub h2

lemma hy_evenKernel_FE (x : ℝ) (hx : 0 < x) :
    evenKernel 0 x = x ^ (-(1/2:ℝ)) * evenKernel 0 x⁻¹ := by
  have h := evenKernel_functional_equation 0 x
  rw [← evenKernel_eq_cosKernel_of_zero] at h
  rw [h, Real.rpow_neg hx.le, one_div, one_div, one_div]

lemma hyH_zero : hyH =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(0:ℝ))) := by
  have h1 : (fun x : ℝ => ((evenKernel 0 x⁻¹ : ℝ) : ℂ) - 1) =O[𝓝[>] 0]
      (fun x : ℝ => x⁻¹ ^ (-(1/2:ℝ))) :=
    (hyA_top (-(1/2:ℝ))).comp_tendsto tendsto_inv_nhdsGT_zero
  have h2 := hy_ofReal_rpow_isBigO (𝓝[>] (0:ℝ)) (-(1/2:ℝ))
  have h3 := h2.mul h1
  have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have h4 : (fun x : ℝ => ((x ^ (-(1/2:ℝ)) : ℝ) : ℂ) * (((evenKernel 0 x⁻¹ : ℝ) : ℂ) - 1))
      =O[𝓝[>] 0] (fun _ : ℝ => (1:ℝ)) := by
    refine h3.congr' (EventuallyEq.refl _ _) ?_
    filter_upwards [hev] with x hx
    rw [Real.inv_rpow hx.le]
    have : 0 < x ^ (-(1/2:ℝ)) := Real.rpow_pos_of_pos hx _
    field_simp
  have h5 : (fun _ : ℝ => (1:ℂ)) =O[𝓝[>] 0] (fun _ : ℝ => (1:ℝ)) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by simp)
  have h6 := h4.sub h5
  have h7 : (fun x : ℝ => x ^ (-(0:ℝ))) = fun _ => (1:ℝ) := by
    funext x; simp
  rw [h7]
  refine h6.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [hev] with x hx
  simp only [hyH]
  rw [hy_evenKernel_FE x hx]
  push_cast
  ring

lemma hyH_contOn : ContinuousOn hyH (Ioi 0) := by
  unfold hyH
  apply ContinuousOn.sub
  · apply ContinuousOn.sub _ continuousOn_const
    exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_evenKernel 0)
  · apply Complex.continuous_ofReal.comp_continuousOn
    exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))

theorem hyH_mellinConvergent (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1/2) :
    MellinConvergent hyH s :=
  mellinConvergent_of_isBigO_rpow (hyH_contOn.locallyIntegrableOn measurableSet_Ioi)
    hyH_top h1 hyH_zero h0


open MeasureTheory

noncomputable def hyB (x : ℝ) : ℂ := (Ioi (1:ℝ)).indicator (fun x : ℝ => ((x ^ (-(1/2:ℝ)) : ℝ) : ℂ)) x

lemma hyB_hasMellin (s : ℂ) (h1 : s.re < 1/2) : HasMellin hyB s (1 / (1/2 - s)) := by
  have hre : (s - 1 + (-(1/2:ℂ))).re < -1 := by simp; linarith
  have hint := integrableOn_Ioi_cpow_of_lt hre (show (0:ℝ) < 1 by norm_num)
  have hval := integral_Ioi_cpow_of_lt hre (show (0:ℝ) < 1 by norm_num)
  have key : ∀ t ∈ Ioi (0:ℝ), (t:ℂ) ^ (s - 1) • hyB t
      = (Ioi (1:ℝ)).indicator (fun t : ℝ => (t:ℂ) ^ (s - 1 + (-(1/2:ℂ)))) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    by_cases h : t ∈ Ioi (1:ℝ)
    · simp only [hyB, indicator_of_mem h, smul_eq_mul]
      rw [Complex.ofReal_cpow ht0.le, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
      push_cast; ring_nf
    · simp [hyB, indicator_of_notMem h]
  have hsub : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  constructor
  · unfold MellinConvergent
    refine (IntegrableOn.congr_fun ?_ (fun t ht => (key t ht).symm) measurableSet_Ioi)
    refine (integrable_indicator_iff measurableSet_Ioi).mpr ?_
    exact hint.mono_measure Measure.restrict_le_self
  · unfold mellin
    rw [setIntegral_congr_fun measurableSet_Ioi key]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hsub, hval]
    have hne : (s - 1 + (-(1/2:ℂ)) + 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hne2 : (1/2 - s) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp only [Complex.ofReal_one, Complex.one_cpow]
    field_simp
    ring_nf
    rw [show (1 - s*2) = -(-1 + s*2) by ring, inv_neg]

noncomputable def hyA (x : ℝ) : ℂ := (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) x

lemma hy_fmodif_ae :
    (hurwitzEvenFEPair 0).f_modif =ᵐ[MeasureTheory.volume.restrict (Ioi 0)]
      (fun x => hyH x + hyA x + hyB x) := by
  have hne : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Ioi (0:ℝ))), x ≠ 1 := by
    apply MeasureTheory.ae_restrict_of_ae
    have := (Set.countable_singleton (1:ℝ)).ae_notMem MeasureTheory.volume
    simpa using this
  filter_upwards [hne, MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx1 hx0
  have hx0' : (0:ℝ) < x := hx0
  simp only [WeakFEPair.f_modif, hyH, hyA, hyB, Pi.add_apply, hurwitzEvenFEPair]
  rcases lt_or_gt_of_ne hx1 with h | h
  · have m1 : x ∉ Ioi (1:ℝ) := by simp; linarith
    have m2 : x ∈ Ioo (0:ℝ) 1 := ⟨hx0', h⟩
    have m3 : x ∈ Ioc (0:ℝ) 1 := ⟨hx0', h.le⟩
    simp [indicator_of_notMem m1, indicator_of_mem m2, indicator_of_mem m3] <;> ring
  · have m1 : x ∈ Ioi (1:ℝ) := h
    have m2 : x ∉ Ioo (0:ℝ) 1 := by simp; intro _; linarith
    have m3 : x ∉ Ioc (0:ℝ) 1 := by simp; intro _; linarith
    simp [indicator_of_mem m1, indicator_of_notMem m2, indicator_of_notMem m3]

/-- On the strip 0 < Re s < 1/2 the Mellin transform of the strip kernel is the completed pair Λ. -/
theorem hyH_mellin (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1/2) :
    mellin hyH s = (hurwitzEvenFEPair 0).Λ s := by
  have hA : HasMellin hyA s (1 / s) := hasMellin_one_Ioc h0
  have hB := hyB_hasMellin s h1
  have hH := hyH_mellinConvergent s h0 h1
  have hHA := hasMellin_add hH hA.1
  have hHAB := hasMellin_add hHA.1 hB.1
  have hm : mellin (hurwitzEvenFEPair 0).f_modif s = mellin (fun x => hyH x + hyA x + hyB x) s := by
    unfold mellin
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioi ?_
    have := hy_fmodif_ae
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioi] at this
    filter_upwards [this] with x hx hx0
    rw [hx hx0]
  have e0 : (hurwitzEvenFEPair 0).Λ s = mellin (hurwitzEvenFEPair 0).f_modif s - 1/s - 1/(1/2 - s) := by
    rw [WeakFEPair.Λ, WeakFEPair.Λ₀]
    simp [hurwitzEvenFEPair]
  rw [e0, hm, hHAB.2, hHA.2, hA.2, hB.2]
  ring

#print axioms hyH_mellin
