set_option autoImplicit false

theorem msl_rh_sharpness_strict_and_monotone_019 (m : Nat) (hm : 1 <= m) : (m - 1) * (m + 2) < m * (m + 1) ∧ (m - 1) * 1 < 1 * (m + 1) := by
  have h : m - 1 + 1 = m := by omega
  constructor
  · have e : (m - 1) * (m + 2) + 2 = m * (m + 1) := by
      rw [← h]; ring_nf; omega
    omega
  · omega
