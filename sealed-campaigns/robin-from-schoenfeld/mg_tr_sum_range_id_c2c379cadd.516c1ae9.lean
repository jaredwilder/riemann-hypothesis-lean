import Mathlib

theorem mg_tr_sum_range_id_c2c379cadd (n : ℕ) : (∑ i ∈ Finset.range n, i) * 2 = n * (n - 1) := by
  exact Finset.sum_range_id_mul_two n
