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

#print axioms hyH_mellinConvergent
