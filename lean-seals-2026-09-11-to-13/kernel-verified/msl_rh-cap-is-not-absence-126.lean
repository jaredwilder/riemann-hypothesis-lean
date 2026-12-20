import Mathlib

set_option autoImplicit false

theorem msl_rh_cap_is_not_absence_126 (P : Nat → Prop) (cap : Nat) (hbelow : ∀ i : Nat, i < cap → ¬ P i) (j : Nat) (hj : cap ≤ j) (hPj : P j) : ∃ k : Nat, P k ∧ cap ≤ k := by
  exact ⟨j, hPj, hj⟩
