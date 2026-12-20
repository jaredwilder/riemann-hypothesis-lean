import Mathlib

set_option autoImplicit false

theorem msl_rh_threshold_instrument_misses_127 (useful : Real → Prop) (t : Real) (ht : 0 < t) (hth : ∀ m : Real, useful m → t ≤ m) : ∃ m : Real, 0 < m ∧ ¬ useful m := by
  refine ⟨t/2, by positivity, ?_⟩
  intro hu
  have := hth (t/2) hu
  linarith
