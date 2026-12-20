import Mathlib

open Filter Topology MeasureTheory

-- Stage C4: integral over (0, inf) of log t * e^-t equals -gamma (Gamma'(1) = -gamma, as an integral).
theorem RM50_log_exp_integral :
    (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ ((1:ℂ) - 1) * (Real.log t * Real.exp (-t))) =
      -(Real.eulerMascheroniConstant : ℂ) := by
  have h1 : HasDerivAt Complex.GammaIntegral
      (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ ((1:ℂ) - 1) * (Real.log t * Real.exp (-t))) 1 :=
    Complex.hasDerivAt_GammaIntegral (by norm_num)
  have h2 : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) 1 :=
    Complex.hasDerivAt_Gamma_one
  have heq : Complex.Gamma =ᶠ[𝓝 1] Complex.GammaIntegral := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (0:ℝ) < (1:ℂ).re)] with s hs
    exact Complex.Gamma_eq_integral hs
  exact h1.unique (h2.congr_of_eventuallyEq heq.symm)

#print axioms RM50_log_exp_integral
