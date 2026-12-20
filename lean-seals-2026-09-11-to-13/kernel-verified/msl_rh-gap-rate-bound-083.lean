import Mathlib

set_option autoImplicit false

theorem msl_rh_gap_rate_bound_083 (g : Real -> Real) (c g0 s : Real) (hc : 0 < c) (hg0 : g 0 = g0) (hg0pos : 0 ≤ g0) (hs : s = g0 / c + 1) (hrate : g (-s) ≤ g 0 - c * s) : g (-s) < 0 := by
  have hcs : c * s = g0 + c := by rw [hs]; field_simp
  rw [hg0, hcs] at hrate
  linarith
