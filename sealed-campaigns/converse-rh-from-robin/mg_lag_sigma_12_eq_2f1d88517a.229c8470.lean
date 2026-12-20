import Mathlib

theorem mg_lag_sigma_12_eq_2f1d88517a  : ((∑ d ∈ (12:ℕ).divisors, d : ℕ) : ℝ) = 28 := by
  exact Real.ext_cauchy rfl
