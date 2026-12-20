set_option autoImplicit false

theorem msl_rh_desnanot_positivity_step_011 (c p dnext dprev : Nat) (hdj : dnext * dprev + p = c * c) (hp : p < c * c) : 0 < dnext := by
  have hne : dnext ≠ 0 := by
    intro h
    rw [h] at hdj
    simp at hdj
    omega
  exact Nat.pos_of_ne_zero hne
