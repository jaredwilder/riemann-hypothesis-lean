import Mathlib

set_option autoImplicit false

theorem msl_rh_closure_void_on_invalid_domain_130 (C : Type) (fails valid : C → Prop) (hloc : ∀ c : C, fails c → ¬ valid c) (x : C) (hv : valid x) : ¬ fails x := by
  intro hf
  exact (hloc x hf) hv
