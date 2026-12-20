import Mathlib

set_option autoImplicit false

theorem msl_rh_finite_verification_never_proves_112 (U : Type) (S : Set U) (x : U) (hx : x ∉ S) : ∃ P : U → Prop, (∀ y ∈ S, P y) ∧ ¬ P x := by
  refine ⟨fun y => y ≠ x, ?_, ?_⟩
  · intro y hy hxy
    exact hx (hxy ▸ hy)
  · simp
