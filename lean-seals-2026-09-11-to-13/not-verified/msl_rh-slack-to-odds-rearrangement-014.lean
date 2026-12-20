set_option autoImplicit false

theorem msl_rh_slack_to_odds_rearrangement_014 (c p s r k : Nat) (hdj : p + s = c * c) : (r * (c * c) ≤ s * (k + r)) ↔ (r * p ≤ k * s) := by
  constructor
  · intro h
    have e : s * (k + r) = s * k + s * r := by ring
    have f : r * (c * c) = r * p + r * s := by
      rw [← hdj]; ring
    omega
  · intro h
    have e : s * (k + r) = s * k + s * r := by ring
    have f : r * (c * c) = r * p + r * s := by
      rw [← hdj]; ring
    omega
