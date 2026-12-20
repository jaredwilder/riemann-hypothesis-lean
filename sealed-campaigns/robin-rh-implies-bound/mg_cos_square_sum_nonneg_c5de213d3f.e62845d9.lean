import Mathlib

theorem mg_cos_square_sum_nonneg_c5de213d3f (N : ℕ) (x : ℝ) : 0 ≤ ∑ k ∈ Finset.range N, (Real.cos ((k:ℝ) * x))^2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
