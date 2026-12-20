import Mathlib

set_option maxHeartbeats 1600000

open Filter Topology

/-- T's s = 1 cancellation, whole: ζ(s) + ζ'(s)/ζ(s) agrees near s = 1 (off 1) with a function analytic at 1 -
the pole +1/(s-1) of ζ and the pole -1/(s-1) of ζ'/ζ cancel. -/
theorem RM08_zeta_logderiv_regular :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
      ∀ᶠ s in 𝓝[≠] (1 : ℂ), riemannZeta s + deriv riemannZeta s / riemannZeta s = g s := by
  set f : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1 with hfdef
  have hloc : ∀ z : ℂ, z ≠ 1 → f =ᶠ[𝓝 z] fun s => (s - 1) * riemannZeta s := by
    intro z hz
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [hfdef, Function.update_of_ne hw]
  have hfd : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ f z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz))).congr_of_eventuallyEq
      (hloc z hz)
  have hfc : ContinuousAt f 1 := by
    rw [hfdef, continuousAt_update_same]
    exact riemannZeta_residue_one
  have hfa : AnalyticAt ℂ f 1 := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hfd hfc
  have hf1 : f 1 = 1 := by simp [hfdef]
  refine ⟨fun s => dslope f 1 s + deriv f s / f s, ?_, ?_⟩
  · have hds : AnalyticAt ℂ (dslope f 1) 1 := by
      obtain ⟨p, hp⟩ := hfa
      exact hp.has_fpower_series_dslope_fslope.analyticAt
    exact hds.add ((hfa.deriv).div hfa (by rw [hf1]; exact one_ne_zero))
  · -- near 1, f s ≠ 0 (f → 1)
    have hne : ∀ᶠ s in 𝓝[≠] (1 : ℂ), f s ≠ 0 := by
      have := hfc.eventually_ne (by rw [hf1]; exact one_ne_zero)
      exact nhdsWithin_le_nhds this
    filter_upwards [hne, self_mem_nhdsWithin] with s hs hs1
    have hfs : f s = (s - 1) * riemannZeta s := by simp [hfdef, Function.update_of_ne hs1]
    have hz : riemannZeta s ≠ 0 := by
      intro h0; apply hs; rw [hfs, h0, mul_zero]
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hderiv : deriv f s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
      rw [(hloc s hs1).deriv_eq]
      have hd := ((hasDerivAt_id s).sub_const (1 : ℂ)).mul (differentiableAt_riemannZeta hs1).hasDerivAt
      have h2 := hd.deriv
      simp only [id] at h2
      rw [show (fun s : ℂ => (s - 1) * riemannZeta s) = ((fun x : ℂ => x - 1) * riemannZeta) from rfl, h2]
      ring
    have hdslope : dslope f 1 s = (f s - 1) / (s - 1) := by
      rw [dslope_of_ne _ hs1, slope_def_field, hf1]
    rw [hdslope, hderiv, hfs]
    field_simp
    ring

#print axioms RM08_zeta_logderiv_regular
