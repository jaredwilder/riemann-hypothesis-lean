import Mathlib

theorem mg_node_T_li_telescope_7288bff136 (lam : ℕ → ℝ) (N : ℕ) : lam N = lam 0 + ∑ k ∈ Finset.range N, (lam (k + 1) - lam k) := by
  exact Finset.eq_sum_range_sub lam N
