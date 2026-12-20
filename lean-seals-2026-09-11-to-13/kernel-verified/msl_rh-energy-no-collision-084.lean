import Mathlib

set_option autoImplicit false

theorem msl_rh_energy_no_collision_084 (E B d : Real) (hB : 0 < B) (hd : 0 < d) (hE : E ≤ B) (hterm : 1 ≤ E * (d * d)) : 1 ≤ B * (d * d) := by
  nlinarith [mul_pos hd hd]
