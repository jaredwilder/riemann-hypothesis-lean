import Mathlib

theorem mg_lag_sigma_360_eq_2b51a6bb81  : ((∑ d ∈ (360:ℕ).divisors, d : ℕ) : ℝ) = 1170 := by
  exact Real.ext_cauchy rfl
