import Mathlib

set_option autoImplicit false

theorem msl_rh_boundary_comparison_069 (P S C r k : Real) (hr : 0 < r) (hk : 0 < k) (hDJ : C = P + S) (hP : 0 < P) (hbnd : (k + r) * P = k * C) : r * P = k * S := by
  subst hDJ
  nlinarith [hbnd]
