import Mathlib

set_option autoImplicit false

theorem msl_rh_no_zero_right_implies_on_line_177 {I : Type*} (s : Finset I) (f : I → ℝ) (sg : I → I) (hmem : ∀ i ∈ s, sg i ∈ s) (hrefl : ∀ i ∈ s, f (sg i) = 1 - f i) (hright : ∀ i ∈ s, ¬ ((1:ℝ)/2 < f i)) : ∀ i ∈ s, f i = 1/2 := by
  intro i hi
  have h1 : ¬ ((1:ℝ)/2 < f i) := hright i hi
  have h2 : ¬ ((1:ℝ)/2 < f (sg i)) := hright (sg i) (hmem i hi)
  have h3 : f (sg i) = 1 - f i := hrefl i hi
  push_neg at h1 h2
  rw [h3] at h2
  linarith
