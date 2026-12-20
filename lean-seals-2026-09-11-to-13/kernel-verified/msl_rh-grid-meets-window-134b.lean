import Mathlib

set_option autoImplicit false

theorem msl_rh_grid_meets_window_134b (h w x t : Real) (hh : 0 < h) (hw : h < w) (ht1 : x < t) (ht2 : t ≤ x + h) : x < t ∧ t < x + w := by
  refine ⟨ht1, ?_⟩
  linarith
