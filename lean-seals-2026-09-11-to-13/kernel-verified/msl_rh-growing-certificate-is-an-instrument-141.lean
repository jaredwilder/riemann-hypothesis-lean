import Mathlib

set_option autoImplicit false

theorem msl_rh_growing_certificate_is_an_instrument_141 (cost : Nat → Nat) (bound : Nat → Prop) (hinst : ∀ f : Nat → Nat, (∀ n : Nat, ∃ m : Nat, n < m ∧ f n < f m) → ∀ n : Nat, bound n) (hgrow : ∀ n : Nat, ∃ m : Nat, n < m ∧ cost n < cost m) (k : Nat) : bound k := by
  exact hinst cost hgrow k
