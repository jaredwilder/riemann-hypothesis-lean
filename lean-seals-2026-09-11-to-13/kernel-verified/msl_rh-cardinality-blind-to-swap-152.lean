import Mathlib

set_option autoImplicit false

theorem msl_rh_cardinality_blind_to_swap_152 (P : Type) (S T : Finset P) (hcard : S.card = T.card) (f : Finset P → Nat) (hf : ∀ A B : Finset P, A.card = B.card → f A = f B) : f S = f T := by
  exact hf S T hcard
