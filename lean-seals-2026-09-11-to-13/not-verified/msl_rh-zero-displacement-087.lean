import Mathlib

set_option autoImplicit false

theorem msl_rh_zero_displacement_087 (R m d : Real) (hm : 0 < m) (hR : 0 ≤ R) (hd : 0 ≤ d) (hslope : m * d ≤ R) : m * d ≤ R ∧ (0 < d → m ≤ R * d⁻¹ * d * d⁻¹ * d) := by
  refine ⟨hslope, ?_⟩
  intro hd0
  have h : d * d⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hd0)
  have : R * d⁻¹ * d * d⁻¹ * d = R := by
    field_simp
  rw [this]
  nlinarith [hslope, hd0]
