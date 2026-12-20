import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_defect_eigen_equation_k21  : ∀ (a L u : ℝ), a ≠ 0 → ∫ v in (-L)..L, 2 * (Real.cosh (a * (u - v)) - 1) * Real.sinh (a * v) = -(Real.sinh (2 * a * L) / a - 2 * L) * Real.sinh (a * u) := by
  intro a L u ha
  have hodd : ∀ f : ℝ → ℝ, (∀ x, f (-x) = - f x) → ∫ v in (-L)..L, f v = 0 := by
    intro f hf
    have h1 : ∫ v in (-L)..L, f v = ∫ v in (-L)..L, f (-v) := by
      rw [intervalIntegral.integral_comp_neg]; simp
    have h2 : ∫ v in (-L)..L, f (-v) = - ∫ v in (-L)..L, f v := by
      simp_rw [hf]; exact intervalIntegral.integral_neg
    linarith
  have hI : ∀ c e : ℝ, ∫ x in c..e, Real.cosh x = Real.sinh e - Real.sinh c := fun c e =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sinh x) (Real.continuous_cosh.intervalIntegrable _ _)
  have hsq : ∫ v in (-L)..L, Real.sinh (a * v) ^ 2 = Real.sinh (2 * a * L) / (2 * a) - L := by
    have h1 : ∀ v : ℝ, Real.sinh (a * v) ^ 2 = Real.cosh ((2 * a) * v) / 2 - 1 / 2 := by
      intro v
      have hc := Real.cosh_two_mul (a * v)
      have hs := Real.cosh_sq (a * v)
      rw [show (2 * a) * v = 2 * (a * v) by ring, hc]
      linarith
    simp_rw [h1]
    have h2a : (2 * a) ≠ 0 := mul_ne_zero two_ne_zero ha
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left (fun x => Real.cosh x) h2a, hI, intervalIntegral.integral_const]
    · simp only [smul_eq_mul, mul_neg, Real.sinh_neg]
      field_simp
      ring
    · exact (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).div_const 2 |>.intervalIntegrable _ _
    · exact intervalIntegrable_const
  have hcs : ∫ v in (-L)..L, Real.cosh (a * v) * Real.sinh (a * v) = 0 := hodd _ (fun x => by simp [mul_neg, Real.cosh_neg, Real.sinh_neg])
  have hs : ∫ v in (-L)..L, Real.sinh (a * v) = 0 := hodd _ (fun x => by simp [mul_neg, Real.sinh_neg])
  have hpt : ∀ v, 2 * (Real.cosh (a * (u - v)) - 1) * Real.sinh (a * v) = (2 * Real.cosh (a * u)) * (Real.cosh (a * v) * Real.sinh (a * v)) - (2 * Real.sinh (a * u)) * Real.sinh (a * v) ^ 2 - 2 * Real.sinh (a * v) := by
    intro v
    rw [show a * (u - v) = a * u - a * v by ring, Real.cosh_sub]
    ring
  simp_rw [hpt]
  have c1 : Continuous fun v => Real.cosh (a * v) * Real.sinh (a * v) := by fun_prop
  have c2 : Continuous fun v => Real.sinh (a * v) ^ 2 := by fun_prop
  have c3 : Continuous fun v => Real.sinh (a * v) := by fun_prop
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcs, hsq, hs]
  · field_simp
    ring
  all_goals first
    | exact ((c1.const_mul _).intervalIntegrable _ _)
    | exact ((c2.const_mul _).intervalIntegrable _ _)
    | exact ((c3.const_mul _).intervalIntegrable _ _)
    | exact (((c1.const_mul _).sub (c2.const_mul _)).intervalIntegrable _ _)
