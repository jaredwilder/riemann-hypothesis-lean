import Mathlib

set_option autoImplicit false

theorem msl_rh_spread_gives_decision_128 (C : Type) (V : C → Real) (real : C → Prop) (L : Real) (hfloor : ∀ c : C, real c → L ≤ V c) (x : C) (hlow : V x < L) : ¬ real x := by
  intro hr
  exact absurd (hfloor x hr) (not_le.mpr hlow)
