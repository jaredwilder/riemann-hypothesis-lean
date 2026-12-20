import Mathlib

theorem mg_an_radical_psi_nonneg_shape_b03028ecee (x : ℝ) (hx : 1 ≤ x) : 0 ≤ Real.log x := by
  exact Real.log_nonneg hx
