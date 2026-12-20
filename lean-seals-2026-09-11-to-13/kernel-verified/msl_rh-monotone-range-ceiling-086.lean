import Mathlib

set_option autoImplicit false

theorem msl_rh_monotone_range_ceiling_086 (E : Real -> Real) (a b : Real) (hab : a ≤ b) (hmono : ∀ x y : Real, a ≤ x → x ≤ y → y ≤ b → E y ≤ E x) (B : Real) (hB : E a ≤ B) : ∀ x : Real, a ≤ x → x ≤ b → E x ≤ B := by
  intro x hax hxb
  exact le_trans (hmono a x le_rfl hax hxb) hB
