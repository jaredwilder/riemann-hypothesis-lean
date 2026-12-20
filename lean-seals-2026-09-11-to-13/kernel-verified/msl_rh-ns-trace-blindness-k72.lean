import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_trace_blindness_k72  : ∀ (b ξ u : ℝ), Complex.normSq ((Real.cosh (b * u) : ℂ) * Complex.exp ((ξ * u : ℝ) * Complex.I)) - Complex.normSq ((Real.sinh (b * u) : ℂ) * Complex.exp ((ξ * u : ℝ) * Complex.I)) = 1 := by
  intro b ξ u
  have h : Complex.normSq (Complex.exp ((ξ * u : ℝ) * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  rw [Complex.normSq_mul, Complex.normSq_mul, h, Complex.normSq_ofReal, Complex.normSq_ofReal]
  have hc := Real.cosh_sq (b * u)
  nlinarith [hc]
