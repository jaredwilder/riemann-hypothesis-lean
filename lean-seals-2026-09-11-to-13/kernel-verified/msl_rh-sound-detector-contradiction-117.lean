import Mathlib

set_option autoImplicit false

theorem msl_rh_sound_detector_contradiction_117 (U : Type) (P : U → Prop) (D : U → Real) (hsound : ∀ x : U, P x → 0 ≤ D x) (y : U) (hfire : D y < 0) : ¬ P y := by
  intro hp
  exact absurd (hsound y hp) (not_le.mpr hfire)
