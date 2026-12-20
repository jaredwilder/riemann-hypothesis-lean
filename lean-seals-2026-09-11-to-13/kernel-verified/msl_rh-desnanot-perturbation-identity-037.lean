set_option autoImplicit false

theorem msl_rh_desnanot_perturbation_identity_037 (c p q s : Nat) (hid : c * c = p + q) : (s * c) * (s * c) = (s * s) * p + (s * s) * q := by
  have h : (s * c) * (s * c) = (s * s) * (c * c) := by ac_rfl
  have h2 : (s * s) * p + (s * s) * q = (s * s) * (p + q) := by
    rw [Nat.mul_add]
  rw [h, hid, h2]
