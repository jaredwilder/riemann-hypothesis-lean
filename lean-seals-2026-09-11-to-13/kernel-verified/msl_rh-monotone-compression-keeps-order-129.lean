import Mathlib

set_option autoImplicit false

theorem msl_rh_monotone_compression_keeps_order_129 (g : Real → Real) (hmono : ∀ x y : Real, x ≤ y → g x ≤ g y) (a b : Real) (hab : a ≤ b) : g a ≤ g b := by
  exact hmono a b hab
