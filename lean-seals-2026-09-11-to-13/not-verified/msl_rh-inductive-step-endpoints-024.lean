set_option autoImplicit false

theorem msl_rh_inductive_step_endpoints_024 (a0 a1 a2 b : Nat) : (a1 + b * a0) * (a1 + b * a0) + 2 * (a0 * a2) = a1 * a1 + b * b * (a0 * a0) + 2 * (a0 * (a2 + b * a1)) := by
  have e1 : (a1 + b * a0) * (a1 + b * a0)
      = a1 * a1 + (b * (a0 * a1) + (b * (a0 * a1) + b * b * (a0 * a0))) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]
  have e2 : 2 * (a0 * (a2 + b * a1)) = 2 * (a0 * a2) + (b * (a0 * a1) + b * (a0 * a1)) := by
    rw [Nat.mul_add, Nat.mul_add]
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.two_mul]
  rw [e1, e2]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
