import Mathlib

/-- Noshiro–Warschawski: on a convex set where `Re (exp (iθ) f') > 0`, `f` is injective. -/
theorem noshiroW_injOn {f : ℂ → ℂ} {S U : Set ℂ} (hS : Convex ℝ S) (hU : IsOpen U)
    (hSU : S ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hpos : ∃ θ : ℝ, ∀ z ∈ S, 0 < (Complex.exp (θ * Complex.I) * deriv f z).re) :
    Set.InjOn f S := by
  obtain ⟨θ, hθ⟩ := hpos
  intro a ha b hb hab
  by_contra hne
  set c : ℂ := b - a with hcdef
  have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hmem : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → a + (t:ℂ) * c ∈ S := by
    intro t ht
    have := hS.add_smul_sub_mem ha hb ht
    simpa [Complex.real_smul, hcdef] using this
  let g : ℝ → ℝ := fun t => (Complex.exp (θ * Complex.I) * f (a + (t:ℂ) * c) / c).re
  let g' : ℝ → ℝ := fun t => (Complex.exp (θ * Complex.I) * deriv f (a + (t:ℂ) * c)).re
  have hder : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have hdf : DifferentiableAt ℂ f (a + (t:ℂ) * c) :=
      hf.differentiableAt (hU.mem_nhds (hSU (hmem t ht)))
    have hp : HasDerivAt (fun w : ℂ => a + w * c) c (t:ℂ) := by
      simpa using ((hasDerivAt_id (t:ℂ)).mul_const c).const_add a
    have hF : HasDerivAt (fun w : ℂ => Complex.exp (θ * Complex.I) * f (a + w * c) / c)
        (Complex.exp (θ * Complex.I) * (deriv f (a + (t:ℂ) * c) * c) / c) (t:ℂ) :=
      ((hdf.hasDerivAt.comp (t:ℂ) hp).const_mul _).div_const c
    have := hF.real_of_complex
    have he : Complex.exp (θ * Complex.I) * (deriv f (a + (t:ℂ) * c) * c) / c
        = Complex.exp (θ * Complex.I) * deriv f (a + (t:ℂ) * c) := by
      field_simp
    rw [he] at this
    exact this
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    fun t ht => (hder t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' (zero_lt_one) hcont
    (fun t ht => hder t (Set.Ioo_subset_Icc_self ht))
  have h1 : g 1 = g 0 := by
    simp only [g]
    have e1 : a + ((1:ℝ):ℂ) * c = b := by simp [hcdef]
    have e0 : a + ((0:ℝ):ℂ) * c = a := by simp
    rw [e1, e0, hab]
  have hz : g' ξ = 0 := by rw [hslope, h1]; simp
  have := hθ _ (hmem ξ (Set.Ioo_subset_Icc_self hξ))
  simp only [g'] at hz
  linarith

/-- Corollary: at most one zero in `S`. -/
theorem noshiroW_zero_unique {f : ℂ → ℂ} {S U : Set ℂ} (hS : Convex ℝ S) (hU : IsOpen U)
    (hSU : S ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hpos : ∃ θ : ℝ, ∀ z ∈ S, 0 < (Complex.exp (θ * Complex.I) * deriv f z).re)
    {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) (hfz : f z = 0) (hfw : f w = 0) : z = w :=
  noshiroW_injOn hS hU hSU hf hpos hz hw (hfz.trans hfw.symm)

#print axioms noshiroW_injOn
#print axioms noshiroW_zero_unique
