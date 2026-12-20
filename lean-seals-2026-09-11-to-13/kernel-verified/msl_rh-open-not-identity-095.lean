import Mathlib

set_option autoImplicit false

theorem msl_rh_open_not_identity_095 (X : Type) (P : X -> Prop) (f : X -> Real) (x0 : X) (hP : P x0) (hf0 : f x0 = 0) (y : X) (hPy : P y) (hfy : f y ≠ 0) : ¬ (∀ z, P z ↔ f z = 0) := by
  intro h
  exact hfy ((h y).mp hPy)
