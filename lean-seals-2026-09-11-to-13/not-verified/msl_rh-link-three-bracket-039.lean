set_option autoImplicit false

theorem msl_rh_link_three_bracket_039 (n : Nat) : (n + 1) * ((2*n + 3) * (2*n + 4)) = (n + 2) * ((2*n + 2) * (2*n + 1)) + 4 * (n + 1) * (n + 2) := by
  simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  omega
