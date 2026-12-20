import Mathlib

theorem mg_node_T_bd_choose_sum_182b303405 (k : ℕ) : ∑ j ∈ Finset.range (k + 1), Nat.choose k j = 2 ^ k := by
  exact Nat.sum_range_choose k
