import Mathlib

set_option autoImplicit false

theorem msl_rh_prefix_agreement_not_extension_140 (f g : Nat → Nat) (n : Nat) (hpre : ∀ k : Nat, k ≤ n → f k = g k) (hbreak : f (n+1) ≠ g (n+1)) : (∀ k : Nat, k ≤ n → f k = g k) ∧ f ≠ g := by
  refine ⟨hpre, ?_⟩
  intro h
  exact hbreak (congrFun h (n+1))
