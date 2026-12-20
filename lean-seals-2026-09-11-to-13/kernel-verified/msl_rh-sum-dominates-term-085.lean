import Mathlib

set_option autoImplicit false

theorem msl_rh_sum_dominates_term_085 (s : Finset Nat) (f : Nat -> Real) (hf : ∀ i ∈ s, 0 ≤ f i) (a : Nat) (ha : a ∈ s) : f a ≤ ∑ i ∈ s, f i := by
  exact Finset.single_le_sum hf ha
