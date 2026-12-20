import Mathlib

set_option autoImplicit false

theorem msl_rh_bounded_times_growing_grows_144 (s e B : Real) (hs : 0 < s) (hgrow : B/s < e) : B < s * e := by
  rw [div_lt_iff₀ hs] at hgrow
  linarith
