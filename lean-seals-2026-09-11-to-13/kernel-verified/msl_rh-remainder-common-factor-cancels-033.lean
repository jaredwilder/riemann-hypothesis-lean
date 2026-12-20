set_option autoImplicit false

theorem msl_rh_remainder_common_factor_cancels_033 (a b m c : Nat) : (c * a) * (c * b) * (m * m) = (c * m) * (c * m) * (a * b) := by
  have h : (c * a) * (c * b) = (c * c) * (a * b) := by ac_rfl
  have h2 : (c * m) * (c * m) = (c * c) * (m * m) := by ac_rfl
  rw [h, h2]
  ac_rfl
