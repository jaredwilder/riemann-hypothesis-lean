import Mathlib

set_option autoImplicit false

theorem msl_rh_asserted_pair_invalidates_097 (H G Gtrue : Real -> Real) (Ident : (Real -> Real) -> (Real -> Real) -> Prop) (hid : Ident H Gtrue) (u : Real) (hne : G u ≠ Gtrue u) : G ≠ Gtrue ∧ ¬ (∀ K, Ident H K → K = G) := by
  have hGG : G ≠ Gtrue := fun h => hne (by rw [h])
  refine ⟨hGG, ?_⟩
  intro hall
  exact hGG (by rw [← hall Gtrue hid])
