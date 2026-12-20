import Mathlib

theorem mg_sp_geom_sum_mul_fc080f2c12 (x : ℝ) (k : ℕ) : (∑ i ∈ Finset.range (k + 1), x ^ i) * (x - 1) = x ^ (k + 1) - 1 := by
  exact geom_sum_mul x (k + 1)
