set_option autoImplicit false

theorem msl_rh_inductive_step_endpoints_023 (a0 a1 a2 b : Nat) : (a1 + b * a0) * (a1 + b * a0) + 2 * (a0 * a2) = a1 * a1 + b * b * (a0 * a0) + 2 * (a0 * (a2 + b * a1)) := by
  simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
