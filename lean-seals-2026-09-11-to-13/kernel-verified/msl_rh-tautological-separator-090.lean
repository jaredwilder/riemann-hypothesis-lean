import Mathlib

set_option autoImplicit false

theorem msl_rh_tautological_separator_090 (X : Type) (P : X -> Prop) (Q : X -> Prop) (hQP : ∀ x, Q x ↔ P x) : (∀ x, Q x → P x) ∧ (∀ x, P x → Q x) ∧ (∀ R : X -> Prop, (∀ x, Q x → R x) ↔ (∀ x, P x → R x)) := by
  refine ⟨fun x hx => (hQP x).mp hx, fun x hx => (hQP x).mpr hx, ?_⟩
  intro R
  constructor
  · intro h x hx; exact h x ((hQP x).mpr hx)
  · intro h x hx; exact h x ((hQP x).mp hx)
