import Mathlib

set_option autoImplicit false

theorem msl_rh_degrading_reach_103 (err : Real -> Real) (d0 k tol : Real) (hk : 1 < k) (hd0 : 0 < d0) (htol : 0 < tol) (hgeom : ∀ d : Real, 0 < d → err d = err d0 * k ^ (0:Nat)) (hbad : tol < err d0) : ∀ d : Real, 0 < d → tol < err d := by
  intro d hd
  rw [hgeom d hd]
  simpa using hbad
