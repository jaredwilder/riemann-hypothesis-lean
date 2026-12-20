import Mathlib

set_option autoImplicit false

theorem msl_rh_retraction_cone_no_wider_123 (P Q : Prop) (hnot : ¬ (P ∧ Q)) (hP : P) : ¬ Q := by
  intro hq
  exact hnot ⟨hP, hq⟩
