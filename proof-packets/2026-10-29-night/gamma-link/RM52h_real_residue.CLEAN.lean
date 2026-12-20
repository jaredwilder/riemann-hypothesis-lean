import Mathlib

open Filter Topology

-- Real-variable residue of zeta at 1: sigma * zeta(1 + sigma) -> 1 as sigma -> 0+ along the reals.
-- Route: zeta(s) - 1/(s-1) -> gamma as s -> 1 (s != 1), composed with s = 1 + sigma; then
-- sigma * (zeta - 1/sigma) -> 0 * gamma = 0 and sigma * zeta = sigma * (zeta - 1/sigma) + 1.
theorem RM52h_real_residue :
    Tendsto (fun σ : ℝ => (σ : ℂ) * riemannZeta ((1 + σ : ℝ) : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : Continuous (fun σ : ℝ => ((1 + σ : ℝ) : ℂ)) := by
    fun_prop
  have hφ0 : Tendsto (fun σ : ℝ => ((1 + σ : ℝ) : ℂ)) (𝓝 0) (𝓝 1) := by
    have h := hcont.tendsto 0
    simpa using h
  have hφ : Tendsto (fun σ : ℝ => ((1 + σ : ℝ) : ℂ)) (𝓝[Set.Ioi 0] 0) (𝓝[({(1:ℂ)}ᶜ : Set ℂ)] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hφ0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσpos : (0:ℝ) < σ := hσ
    show ((1 + σ : ℝ) : ℂ) ∈ ({(1:ℂ)}ᶜ : Set ℂ)
    intro h
    have h0 : ((1 + σ : ℝ) : ℂ) = 1 := Set.mem_singleton_iff.mp h
    have h' : (1 + σ : ℝ) = 1 := by exact_mod_cast h0
    linarith
  have hζ := tendsto_riemannZeta_sub_one_div.comp hφ
  have hσ0 : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using h
  have h3 := hσ0.mul hζ
  rw [zero_mul] at h3
  have h4 := h3.add_const 1
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσpos : (0:ℝ) < σ := hσ
  have hne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσpos.ne'
  have key : ((1 + σ : ℝ) : ℂ) - 1 = (σ : ℂ) := by
    push_cast
    ring
  show (σ : ℂ) * (riemannZeta ((1 + σ : ℝ) : ℂ) - 1 / (((1 + σ : ℝ) : ℂ) - 1)) + 1
      = (σ : ℂ) * riemannZeta ((1 + σ : ℝ) : ℂ)
  rw [key, mul_sub, mul_one_div_cancel hne]
  ring

#print axioms RM52h_real_residue
