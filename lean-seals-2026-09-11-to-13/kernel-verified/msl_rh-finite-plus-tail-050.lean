import Mathlib

set_option autoImplicit false

theorem msl_rh_finite_plus_tail_050 (P : Nat -> Prop) (R : Nat) : ((∀ r, r <= R -> P r) ∧ (∀ r, R < r -> P r)) <-> (∀ r, P r) := by
  constructor
  · intro h
    intro r
    by_cases hr : r <= R
    · exact h.1 r hr
    · exact h.2 r (by omega)
  · intro h
    exact ⟨fun r _ => h r, fun r _ => h r⟩
