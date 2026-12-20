import Mathlib

theorem mg_weil_sq_sum_nonneg_3b4f8a8c35 (n : ℕ) (f : ℕ → ℝ) : 0 ≤ ∑ i ∈ Finset.range n, (f i)^4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
