import Mathlib

set_option autoImplicit false

theorem msl_rh_richardson_exact_105 (f : Real -> Real) (L c : Real) (hlin : ∀ d : Real, f d = L + c * d) (d : Real) : 2 * f (d/2) - f d = L := by
  rw [hlin (d/2), hlin d]
  ring
