import Mathlib

set_option autoImplicit false

theorem msl_rh_transpose_reciprocal_law_007 (p q u v rr kk : Real) (hp : p ≠ 0) (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hr : rr ≠ 0) (hk : kk ≠ 0) : ((rr / kk) * ((p * q) / (u * v))) * ((kk / rr) * ((v * u) / (q * p))) = 1 := by
  field_simp
