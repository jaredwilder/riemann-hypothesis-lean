import Mathlib

theorem mg_w_range_sum_nonneg_bfb02573a0  : ∀ n : ℕ, (0 : ℝ) ≤ ∑ k ∈ Finset.range n, (k : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
