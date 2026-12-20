set_option autoImplicit false

theorem msl_rh_transpose_reciprocal_core_008 (p q u v rr kk : Nat) : (rr * (p * q)) * (kk * (v * u)) = (kk * (u * v)) * (rr * (q * p)) := by
  simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
