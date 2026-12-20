import Mathlib

theorem mg_weil_sum_nonneg_5ff7fb09f3  : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ i ∈ s, 0 ≤ f i) → 0 ≤ ∑ i ∈ s, f i := by
  (expose_names; exact Finset.sum_nonneg h)
