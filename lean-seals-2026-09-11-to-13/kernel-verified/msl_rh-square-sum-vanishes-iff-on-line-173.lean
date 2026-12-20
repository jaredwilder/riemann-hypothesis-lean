import Mathlib

set_option autoImplicit false

theorem msl_rh_square_sum_vanishes_iff_on_line_173 {I : Type*} (s : Finset I) (f : I → ℝ) : (∑ i ∈ s, (f i - 1/2)^2 = 0) ↔ (∀ i ∈ s, f i = 1/2) := by
  constructor
  · intro h i hi
    have hnn : ∀ j ∈ s, (0:ℝ) ≤ (f j - 1/2)^2 := fun j _ => sq_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h i hi
    have h2 : f i - 1/2 = 0 := by
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro h
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [h i hi]
    norm_num
