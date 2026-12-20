set_option autoImplicit false

theorem msl_rh_two_obligations_independent_035 (Row Mono Crit : Prop) (hred : Row -> Mono -> Crit) (hwit : Row ∧ ¬ Mono) : ¬ (Row -> Mono) := by
  intro h
  exact hwit.2 (h hwit.1)
