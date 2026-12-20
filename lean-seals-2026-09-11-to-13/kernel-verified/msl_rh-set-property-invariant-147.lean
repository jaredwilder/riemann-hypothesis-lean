import Mathlib

set_option autoImplicit false

theorem msl_rh_set_property_invariant_147 (A : Type) (S : Set A) (f : Set A → Nat) (g : A → A) (hpres : g '' S = S) : f (g '' S) = f S := by
  rw [hpres]
