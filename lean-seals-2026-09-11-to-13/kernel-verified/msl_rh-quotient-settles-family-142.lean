import Mathlib

set_option autoImplicit false

theorem msl_rh_quotient_settles_family_142 (U C : Type) (q : U → C) (P : U → Prop) (hclass : ∀ c : C, ∀ u : U, q u = c → P u) (x : U) : P x := by
  exact hclass (q x) x rfl
