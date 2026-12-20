set_option autoImplicit false

theorem msl_rh_two_step_induction_013 (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (hstep : ∀ n, P n → P (n+1) → P (n+2)) (n : Nat) : P n := by
  have key : ∀ m, P m ∧ P (m+1) := by
    intro m
    induction m with
    | zero => exact ⟨h0, h1⟩
    | succ j ih => exact ⟨ih.2, hstep j ih.1 ih.2⟩
  exact (key n).1
