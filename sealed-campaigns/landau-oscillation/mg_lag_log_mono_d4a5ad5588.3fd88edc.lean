import Mathlib

theorem mg_lag_log_mono_d4a5ad5588 (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : Real.log x ≤ Real.log y := by
  exact Real.log_le_log hx hxy
