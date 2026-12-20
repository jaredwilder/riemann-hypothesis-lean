import Mathlib

theorem mg_tr_sum_nonneg_gen_cc82fbed0c (s : Finset ℕ) (f : ℕ → ℝ) (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i := by
  exact Finset.sum_nonneg h
