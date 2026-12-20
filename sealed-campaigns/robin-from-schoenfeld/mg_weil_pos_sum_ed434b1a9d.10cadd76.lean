import Mathlib

theorem mg_weil_pos_sum_ed434b1a9d (s : Finset ℕ) (w : ℕ → ℝ) (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) : 0 < ∑ i ∈ s, w i := by
  exact Finset.sum_pos hw hs
