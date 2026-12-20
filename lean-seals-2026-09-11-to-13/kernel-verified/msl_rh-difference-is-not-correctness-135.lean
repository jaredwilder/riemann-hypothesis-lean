import Mathlib

set_option autoImplicit false

theorem msl_rh_difference_is_not_correctness_135 (a b ta tb : Nat) (hne : a ≠ b) (hwa : a ≠ ta) (hwb : b ≠ tb) : (a ≠ b) ∧ ¬ (a = ta ∧ b = tb) := by
  refine ⟨hne, ?_⟩
  rintro ⟨h1, h2⟩
  exact hwa h1
