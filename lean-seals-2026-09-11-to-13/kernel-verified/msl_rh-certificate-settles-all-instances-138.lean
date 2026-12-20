import Mathlib

set_option autoImplicit false

theorem msl_rh_certificate_settles_all_instances_138 (P Q : Nat → Prop) (himp : ∀ n : Nat, P n → Q n) (hall : ∀ n : Nat, P n) (m : Nat) : Q m := by
  exact himp m (hall m)
