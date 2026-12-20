import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_sinh_square_integral_gap2b  : ∀ (a L : ℝ), a ≠ 0 → ∫ v in (-L)..L, Real.sinh (a * v) ^ 2 = Real.sinh (2 * a * L) / (2 * a) - L := by
  intro a L ha
  have h1 : ∀ v : ℝ, Real.sinh (a * v) ^ 2 = Real.cosh ((2 * a) * v) / 2 - 1 / 2 := by
    intro v
    have hc := Real.cosh_two_mul (a * v)
    have hs := Real.cosh_sq (a * v)
    rw [show (2 * a) * v = 2 * (a * v) by ring, hc]
    linarith
  have hI : ∀ c e : ℝ, ∫ x in c..e, Real.cosh x = Real.sinh e - Real.sinh c := fun c e =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sinh x) (Real.continuous_cosh.intervalIntegrable _ _)
  simp_rw [h1]
  have h2a : (2 * a) ≠ 0 := mul_ne_zero two_ne_zero ha
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left (fun x => Real.cosh x) h2a, hI, intervalIntegral.integral_const]
  · simp only [smul_eq_mul, mul_neg, Real.sinh_neg]
    field_simp
    ring
  · exact (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).div_const 2 |>.intervalIntegrable _ _
  · exact intervalIntegrable_const
