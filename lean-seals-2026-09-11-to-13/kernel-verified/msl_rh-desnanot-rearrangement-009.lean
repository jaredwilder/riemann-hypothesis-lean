set_option autoImplicit false

theorem msl_rh_desnanot_rearrangement_009 (c p s : Nat) (hdj : s + p = c * c) : c * c - p = s ∧ p ≤ c * c ∧ s ≤ c * c := by
  refine ⟨by omega, by omega, by omega⟩
