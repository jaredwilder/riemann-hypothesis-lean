import Mathlib

theorem mg_L13_psi_succ_split_06ce4f1d4c  : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), (ArithmeticFunction.vonMangoldt n : ℝ) = ∑ n ∈ Finset.range N, (ArithmeticFunction.vonMangoldt n : ℝ) + (ArithmeticFunction.vonMangoldt N : ℝ) := by
  (expose_names; exact Finset.sum_range_succ (⇑ArithmeticFunction.vonMangoldt) N)
