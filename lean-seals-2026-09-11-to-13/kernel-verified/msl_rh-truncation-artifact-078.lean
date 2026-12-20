import Mathlib

set_option autoImplicit false

theorem msl_rh_truncation_artifact_078 (p q r t : Real) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ht : 0 < t) (hneg : p * 0 - q * r < 0) (hbig : q * r < p * t) : p * 0 - q * r < 0 ∧ 0 < p * t - q * r := by
  constructor
  · linarith
  · linarith
