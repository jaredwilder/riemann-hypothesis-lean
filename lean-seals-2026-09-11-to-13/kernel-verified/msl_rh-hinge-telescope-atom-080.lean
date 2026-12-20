import Mathlib

set_option autoImplicit false

theorem msl_rh_hinge_telescope_atom_080 (r1 r2 r3 r4 : Real) (h1 : 0 < r4) (h2 : r4 ≤ r3) (h3 : r3 ≤ r2) (h4 : r2 ≤ r1) : r3 * r4 ≤ r1 * r2 := by
  have hr3 : 0 < r3 := lt_of_lt_of_le h1 h2
  have hr2 : 0 < r2 := lt_of_lt_of_le hr3 h3
  nlinarith
