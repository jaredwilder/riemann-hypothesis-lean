import Mathlib

set_option autoImplicit false

theorem msl_rh_truncated_run_bounds_nothing_above_136 (P : Nat → Prop) (N : Nat) (htested : ∀ k : Nat, k ≤ N → P k) (m : Nat) (hm : N < m) (hnot : ¬ P m) : (∀ k : Nat, k ≤ N → P k) ∧ ¬ (∀ k : Nat, P k) := by
  refine ⟨htested, ?_⟩
  intro hall
  exact hnot (hall m)
