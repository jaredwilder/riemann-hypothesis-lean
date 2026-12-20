import Mathlib

open Filter Topology

/-- If f is analytic at ρ, not locally zero, and f' = K f near ρ with K continuous at ρ, then f ρ ≠ 0.
(T's last step: zeta' = K zeta with K analytic forbids a zero.) -/
theorem RM10b_no_zero_of_ode (f K : ℂ → ℂ) (ρ : ℂ) (hf : AnalyticAt ℂ f ρ) (hK : ContinuousAt K ρ)
    (hnz : ¬ ∀ᶠ z in 𝓝 ρ, f z = 0) (hode : ∀ᶠ z in 𝓝 ρ, deriv f z = K z * f z) : f ρ ≠ 0 := by
  intro h0
  obtain ⟨n, g, hg, hg0, hfg⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnz
  simp only [smul_eq_mul] at hfg
  have hn : n ≠ 0 := by
    rintro rfl
    have := hfg.self_of_nhds
    simp at this
    rw [this] at h0
    exact hg0 h0
  have hder : ∀ᶠ z in 𝓝 ρ, deriv f z = (n:ℂ) * (z - ρ) ^ (n - 1) * g z + (z - ρ) ^ n * deriv g z := by
    have hfg' := hfg.eventually_nhds
    have hgd := hg.eventually_analyticAt
    filter_upwards [hfg', hgd] with z hz hgz
    have hz' : f =ᶠ[𝓝 z] fun w => (w - ρ) ^ n * g w := hz
    rw [hz'.deriv_eq]
    have h1 : HasDerivAt (fun w => (w - ρ) ^ n) ((n:ℂ) * (z - ρ) ^ (n - 1) * 1) z :=
      ((hasDerivAt_id z).sub_const ρ).pow n
    have h2 := h1.mul hgz.differentiableAt.hasDerivAt
    rw [show (fun w => (w - ρ) ^ n * g w) = (fun w => (w - ρ) ^ n) * g from rfl, h2.deriv]; ring
  set h : ℂ → ℂ := fun z => (n:ℂ) * g z + (z - ρ) * deriv g z - K z * ((z - ρ) * g z) with hdef
  have hcont : ContinuousAt h ρ := by
    have hgc := hg.continuousAt
    have hdg := hg.deriv.continuousAt
    exact ((continuousAt_const.mul hgc).add ((continuousAt_id.sub continuousAt_const).mul hdg)).sub
      (hK.mul ((continuousAt_id.sub continuousAt_const).mul hgc))
  have hzero : ∀ᶠ z in 𝓝[≠] ρ, h z = 0 := by
    have hall := hder.and (hode.and hfg)
    filter_upwards [nhdsWithin_le_nhds hall, self_mem_nhdsWithin] with z hz hzne
    obtain ⟨hd, ho, hf'⟩ := hz
    have hzρ : z - ρ ≠ 0 := sub_ne_zero.2 hzne
    rw [ho, hf'] at hd
    have hpow : (z - ρ) ^ n = (z - ρ) ^ (n - 1) * (z - ρ) := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    rw [hpow] at hd
    have hp : (z - ρ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hzρ
    simp only [hdef]
    apply mul_left_cancel₀ hp
    linear_combination (-1 : ℂ) * hd
  have hlim : Tendsto h (𝓝[≠] ρ) (𝓝 (h ρ)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto h (𝓝[≠] ρ) (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun z hz => hz.symm)
  have heq := tendsto_nhds_unique hlim hlim0
  have hng : (n:ℂ) * g ρ = 0 := by simpa [hdef] using heq
  exact hg0 ((mul_eq_zero.1 hng).resolve_left (by exact_mod_cast hn))

#print axioms RM10b_no_zero_of_ode
