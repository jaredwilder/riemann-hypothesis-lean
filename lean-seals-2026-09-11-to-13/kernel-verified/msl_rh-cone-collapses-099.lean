import Mathlib

set_option autoImplicit false

theorem msl_rh_cone_collapses_099 (s : Finset Nat) (W : Nat -> Real) (a : Nat -> Real) (ha : ∀ i ∈ s, 0 ≤ a i) (hW : ∀ i ∈ s, 0 ≤ W i) : 0 ≤ ∑ i ∈ s, a i * W i := by
  refine Finset.sum_nonneg ?_
  intro i hi
  exact mul_nonneg (ha i hi) (hW i hi)
