set_option autoImplicit false

theorem msl_rh_brascamp_lieb_kill_030 (a b : Nat) (hb : 0 < b) : ((2 * b <= a) <-> ¬ (a < 2 * b)) ∧ ¬ (2 * 1000000000000000 <= 865700425049663) ∧ (865700425049663 * 2310268 < 2000000000000000 * 1000000) := by
  constructor
  · constructor
    · intro h
      omega
    · intro h
      omega
  constructor
  · intro h
    omega
  · omega
