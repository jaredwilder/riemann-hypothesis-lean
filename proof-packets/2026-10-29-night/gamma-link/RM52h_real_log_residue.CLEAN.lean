import Mathlib

open Filter Topology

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

-- Bonus: log form for real zeta. Real part of sigma * zeta(1+sigma) -> 1, so log(re zeta) + log sigma -> 0.
theorem RM52h_real_log_residue :
    Tendsto (fun σ : ℝ => Real.log (riemannZeta ((1 + σ : ℝ) : ℂ)).re + Real.log σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hre : Tendsto (fun σ : ℝ => σ * (riemannZeta ((1 + σ : ℝ) : ℂ)).re) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := (Complex.continuous_re.tendsto (1:ℂ)).comp RM52h_real_residue
    rw [Complex.one_re] at h
    refine h.congr' ?_
    filter_upwards with σ
    simp
  have hpos : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < σ * (riemannZeta ((1 + σ : ℝ) : ℂ)).re :=
    hre.eventually (lt_mem_nhds zero_lt_one)
  have hlog := ((Real.continuousAt_log one_ne_zero).tendsto).comp hre
  rw [Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hpos] with σ hσ hp
  have hσpos : (0:ℝ) < σ := hσ
  have hr : 0 < (riemannZeta ((1 + σ : ℝ) : ℂ)).re := by
    by_contra hc
    push_neg at hc
    nlinarith
  show Real.log (σ * (riemannZeta ((1 + σ : ℝ) : ℂ)).re)
      = Real.log (riemannZeta ((1 + σ : ℝ) : ℂ)).re + Real.log σ
  rw [Real.log_mul hσpos.ne' hr.ne']
  ring

#print axioms RM52h_real_log_residue
