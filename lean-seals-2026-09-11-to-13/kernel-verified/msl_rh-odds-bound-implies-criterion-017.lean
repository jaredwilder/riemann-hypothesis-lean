set_option autoImplicit false

theorem msl_rh_odds_bound_implies_criterion_017 (c p s r k : Nat) (hdj : p + s = c * c) (hpos : 0 < c * c) (hr : 0 < r) (hbound : r * p ≤ k * s) : 0 < s := by
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h
    have hz : k * 0 = 0 := Nat.mul_zero k
    rw [hz] at hbound
    have hrp : r * p = 0 := Nat.le_zero.mp hbound
    rcases Nat.mul_eq_zero.mp hrp with h1 | h2
    · omega
    · subst h2
      omega
  · exact h
