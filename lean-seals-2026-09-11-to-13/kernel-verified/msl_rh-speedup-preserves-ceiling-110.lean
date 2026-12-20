import Mathlib

set_option autoImplicit false

theorem msl_rh_speedup_preserves_ceiling_110 (T g N : Real) (hT : 0 < T) (hg : 0 < g) (hN : 0 < N) : 0 < 4*T/(g*N) := by
  have h : 0 < g*N := mul_pos hg hN
  positivity
