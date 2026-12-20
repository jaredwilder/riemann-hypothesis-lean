import Mathlib

theorem mg_l_telescope_25841fe96d  : ∀ (lam : ℕ → ℝ) (N : ℕ), lam N - lam 0 = ∑ k ∈ Finset.range N, (lam (k + 1) - lam k) := by
  (expose_names; exact Eq.symm (Finset.sum_range_sub lam N))
