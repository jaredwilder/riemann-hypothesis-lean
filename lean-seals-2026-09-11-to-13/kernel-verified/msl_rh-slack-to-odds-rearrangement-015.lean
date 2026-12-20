set_option autoImplicit false

theorem msl_rh_slack_to_odds_rearrangement_015 (c p s r k : Nat) (hdj : p + s = c * c) : (r * (c * c) ≤ s * (k + r)) ↔ (r * p ≤ k * s) := by
  have e1 : s * (k + r) = s * k + s * r := Nat.mul_add s k r
  have e2 : r * (c * c) = r * p + r * s := by
    rw [← hdj]
    exact Nat.mul_add r p s
  have e3 : s * r = r * s := Nat.mul_comm s r
  have e4 : s * k = k * s := Nat.mul_comm s k
  omega
