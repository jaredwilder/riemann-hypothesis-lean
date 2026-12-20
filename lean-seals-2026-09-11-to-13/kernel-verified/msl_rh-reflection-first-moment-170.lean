import Mathlib

set_option autoImplicit false

theorem msl_rh_reflection_first_moment_170 {I : Type*} [DecidableEq I] (s : Finset I) (f : I → ℝ) (sg : ∀ i ∈ s, I) (hmem : ∀ i (hi : i ∈ s), sg i hi ∈ s) (hinv : ∀ i (hi : i ∈ s), sg (sg i hi) (hmem i hi) = i) (hrefl : ∀ i (hi : i ∈ s), f (sg i hi) = 1 - f i) : ∑ i ∈ s, (f i - 1/2) = 0 := by
  refine Finset.sum_involution sg ?_ ?_ hmem hinv
  · intro i hi
    have := hrefl i hi
    rw [this]
    ring
  · intro i hi hne
    intro hfix
    apply hne
    have h1 := hrefl i hi
    rw [hfix] at h1
    linarith
