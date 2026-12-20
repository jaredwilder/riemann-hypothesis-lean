import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_lipschitz_norm_integral_d24  : ∀ (a L : ℝ), a ≠ 0 → ∫ v in (-L)..L, (Real.cosh (a * v) ^ 2 + Real.sinh (a * v) ^ 2) = Real.sinh (2 * a * L) / a := by
  intro a L ha
  have hI : ∀ c e : ℝ, ∫ x in c..e, Real.cosh x = Real.sinh e - Real.sinh c := fun c e =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sinh x) (Real.continuous_cosh.intervalIntegrable _ _)
  have h1 : ∀ v : ℝ, Real.cosh (a * v) ^ 2 + Real.sinh (a * v) ^ 2 = Real.cosh ((2 * a) * v) := by
    intro v
    rw [show (2 * a) * v = 2 * (a * v) by ring, Real.cosh_two_mul]
  simp_rw [h1]
  have h2a : (2 * a) ≠ 0 := mul_ne_zero two_ne_zero ha
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cosh x) h2a, hI]
  simp only [smul_eq_mul, mul_neg, Real.sinh_neg]
  field_simp
  ring
