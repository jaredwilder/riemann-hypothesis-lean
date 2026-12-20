import Mathlib

set_option autoImplicit false

theorem msl_rh_weak_selectivity_needs_repeats_169 (v n : ℝ) (hn : 0 < n) (hr : v ≤ (3/2) * n) (c : ℝ) (hc : (3/2) * n < c) : v < c := by
  linarith
