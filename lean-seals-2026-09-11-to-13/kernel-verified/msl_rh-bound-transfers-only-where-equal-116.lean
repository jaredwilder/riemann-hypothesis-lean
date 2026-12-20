import Mathlib

set_option autoImplicit false

theorem msl_rh_bound_transfers_only_where_equal_116 (f g : Real → Real) (B : Real) (S : Set Real) (heq : ∀ x ∈ S, f x = g x) (hbd : ∀ x ∈ S, f x ≤ B) (y : Real) (hy : y ∈ S) : g y ≤ B := by
  rw [← heq y hy]
  exact hbd y hy
