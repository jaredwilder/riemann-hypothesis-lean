import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_line_annihilation_forces_odd_gap1b  : ∀ (h : ℂ → ℂ), Differentiable ℂ h → (∀ y : ℝ, h ((y:ℂ) * Complex.I) + h (-((y:ℂ) * Complex.I)) = 0) → ∀ w, h (-w) = -h w := by
  intro h hd hline w
  set g : ℂ → ℂ := fun z => h z + h (-z) with hg
  have gd : Differentiable ℂ g := hd.add (hd.comp differentiable_neg)
  have gan : AnalyticOnNhd ℂ g Set.univ := fun z _ => gd.analyticAt z
  have hfreq : ∃ᶠ z in nhdsWithin (0:ℂ) {(0:ℂ)}ᶜ, g z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨ε, hε, hsub⟩
    have he2 : 0 < ε / 2 := half_pos hε
    refine ⟨((ε/2 : ℝ):ℂ) * Complex.I, hsub ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he2]
      linarith
    · exact Set.mem_compl_singleton_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr he2.ne') Complex.I_ne_zero)
    · simpa [hg] using hline (ε/2)
  have hz := gan.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0) hfreq (Set.mem_univ w)
  have h2 : h w + h (-w) = 0 := by simpa [hg] using hz
  linear_combination h2
