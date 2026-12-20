set_option autoImplicit false

theorem msl_rh_corner_condition_016 (p c : Nat) (h : p < c) : (p < c - p) ↔ (2 * p < c) := by
  omega
