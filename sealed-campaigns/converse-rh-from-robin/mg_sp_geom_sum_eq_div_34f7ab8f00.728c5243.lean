import Mathlib

theorem mg_sp_geom_sum_eq_div_34f7ab8f00 (x : ℝ) (hx : x ≠ 1) (k : ℕ) : ∑ i ∈ Finset.range k, x ^ i = (x ^ k - 1) / (x - 1) := by
  exact geom_sum_eq hx k
