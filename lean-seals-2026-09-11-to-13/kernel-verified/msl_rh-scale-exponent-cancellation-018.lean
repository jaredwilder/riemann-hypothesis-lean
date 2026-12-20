set_option autoImplicit false

theorem msl_rh_scale_exponent_cancellation_018 (r a b c : Nat) (hr : 1 ≤ r) (h : a + b = 2 * c) : r * a + r * b = (r + 1) * c + (r - 1) * c := by
  have l : r * a + r * b = r * (a + b) := (Nat.mul_add r a b).symm
  have m : (r + 1) * c + (r - 1) * c = ((r + 1) + (r - 1)) * c := (Nat.add_mul (r + 1) (r - 1) c).symm
  have n : (r + 1) + (r - 1) = 2 * r := by omega
  rw [l, h, m, n]
  rw [← Nat.mul_assoc, Nat.mul_comm r 2]
