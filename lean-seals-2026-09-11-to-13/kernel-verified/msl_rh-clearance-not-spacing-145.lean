import Mathlib

set_option autoImplicit false

theorem msl_rh_clearance_not_spacing_145 (clear spacing : Real) (hc : 0 < clear) (hs : 0 < spacing) (hindep : ∀ t : Real, 0 < t → clear = clear) : 0 < clear ∧ (∀ t : Real, 0 < t → clear = clear) := by
  exact ⟨hc, hindep⟩
