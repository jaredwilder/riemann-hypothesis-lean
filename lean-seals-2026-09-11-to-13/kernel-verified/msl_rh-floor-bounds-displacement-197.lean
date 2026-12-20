import Mathlib

set_option autoImplicit false

theorem msl_rh_floor_bounds_displacement_197 {I : Type*} (s : Finset I) (f : I → ℝ) (ε : ℝ) (hsum : ∑ j ∈ s, (f j - 1/2)^2 ≤ ε) : ∀ i ∈ s, |f i - 1/2| ≤ Real.sqrt ε := by
  intro i hi
  have hnn : ∀ j ∈ s, (0:ℝ) ≤ (f j - 1/2)^2 := fun j _ => sq_nonneg _
  have hterm : (f i - 1/2)^2 ≤ ∑ j ∈ s, (f j - 1/2)^2 :=
    Finset.single_le_sum hnn hi
  have hle : (f i - 1/2)^2 ≤ ε := le_trans hterm hsum
  have h1 : |f i - 1/2| = Real.sqrt ((f i - 1/2)^2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h1]
  exact Real.sqrt_le_sqrt hle
