import Mathlib

set_option autoImplicit false

theorem msl_rh_radial_weight_integral_212 (r ε : ℝ) (hε : 0 < ε) (hle : ε ≤ r) : (∫ ρ in ε..r, (ρ * Real.log r - ρ * Real.log ρ)) = r^2/4 - (ε^2/2 * Real.log r - ε^2/2 * Real.log ε + ε^2/4) := by
  have key : ∀ x ∈ Set.uIcc ε r, HasDerivAt
      (fun ρ : ℝ => ρ^2 / 2 * Real.log r - ρ^2 / 2 * Real.log ρ + ρ^2 / 4)
      (x * Real.log r - x * Real.log x) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hε hx.1)
    have h1 : HasDerivAt (fun ρ : ℝ => ρ^2 / 2 * Real.log r) (x * Real.log r) x := by
      have : HasDerivAt (fun ρ : ℝ => ρ^2 / 2) x x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      simpa using this.mul_const (Real.log r)
    have hA : HasDerivAt (fun ρ : ℝ => ρ^2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have hB : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have h2 : HasDerivAt (fun ρ : ℝ => ρ^2 / 2 * Real.log ρ) (x * Real.log x + x / 2) x := by
      have := hA.mul hB
      convert this using 1
      field_simp
      ring
    have h3 : HasDerivAt (fun ρ : ℝ => ρ^2 / 4) (x / 2) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 4
    have := (h1.sub h2).add h3
    convert this using 1
    ring
  have hcont : ContinuousOn (fun x : ℝ => x * Real.log r - x * Real.log x) (Set.uIcc ε r) := by
    rw [Set.uIcc_of_le hle]
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.mul (by fun_prop) ?_)
    refine Real.continuousOn_log.mono ?_
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hε hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key (hcont.intervalIntegrable)]
  ring
