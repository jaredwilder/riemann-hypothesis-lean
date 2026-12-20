import Mathlib

theorem mg_L20_range_sum_cast_c0238fd2c5  : ∀ N : ℕ, (0 : ℝ) ≤ ∑ n ∈ Finset.range N, (n : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
