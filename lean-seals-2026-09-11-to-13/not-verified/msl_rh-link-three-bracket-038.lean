set_option autoImplicit false

theorem msl_rh_link_three_bracket_038 (k : Nat) (hk : 1 <= k) : k * ((2*k+1) * (2*k+2)) = (k+1) * ((2*k) * (2*k-1)) + 4*k*(k+1) ∧ (True -> True) := by
  constructor
  · have e : k * ((2*k+1) * (2*k+2)) = (k+1) * ((2*k) * (2*k-1)) + 4*k*(k+1) := by
      have h : 2*k - 1 + 1 = 2*k := by omega
      have hm : (k+1) * ((2*k) * (2*k-1)) + (k+1) * (2*k) = (k+1) * ((2*k) * (2*k-1) + 2*k) := by
        rw [Nat.mul_add]
      have hs : (2*k) * (2*k-1) + 2*k = (2*k) * (2*k) := by
        rw [← h]
        rw [Nat.mul_add, Nat.mul_one]
      nlinarith [h, hs]
    exact e
  · intro hD
    omega
