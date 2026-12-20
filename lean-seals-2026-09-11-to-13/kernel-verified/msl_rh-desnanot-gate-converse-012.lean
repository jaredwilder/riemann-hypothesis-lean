set_option autoImplicit false

theorem msl_rh_desnanot_gate_converse_012 (c p dnext dprev : Nat) (hdj : dnext * dprev + p = c * c) (hp : c * c ≤ p) (hprev : 0 < dprev) : dnext = 0 := by
  have h : dnext * dprev = 0 := by omega
  rcases Nat.mul_eq_zero.mp h with h1 | h2
  · exact h1
  · omega
