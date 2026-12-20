import Mathlib

set_option autoImplicit false

theorem msl_rh_similarity_preserves_ratio_168 (s : ℝ) (hs : 0 < s) (x y : ℝ) (hy : y ≠ 0) : (x / s) / (y / s) = x / y := by
  field_simp
