import Mathlib

set_option autoImplicit false

theorem msl_rh_envelope_not_pointwise_092 (r : Nat -> Real) (N M : Nat) (eps B : Real) (hsmall : |r N| ≤ eps) (hbig : B < |r M|) (hgap : eps < B) : ¬ (∀ k, |r k| ≤ eps) := by
  intro h
  have := h M
  linarith
