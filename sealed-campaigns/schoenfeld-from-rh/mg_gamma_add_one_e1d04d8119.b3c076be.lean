import Mathlib

theorem mg_gamma_add_one_e1d04d8119 (x : ℝ) (hx : x ≠ 0) : Real.Gamma (x + 1) = x * Real.Gamma x := by
  exact Real.Gamma_add_one hx
