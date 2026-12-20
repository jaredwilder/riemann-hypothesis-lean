set_option autoImplicit false

theorem msl_rh_sharpness_strict_and_monotone_020 (n : Nat) : n * (n + 3) < (n + 1) * (n + 2) ∧ n * 1 < 1 * (n + 2) := by
  have h1 : (n + 1) * (n + 2) = n * n + n * 2 + (n + 2) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  have h2 : n * (n + 3) = n * n + n * 3 := by
    rw [Nat.mul_add]
  constructor
  · omega
  · omega
