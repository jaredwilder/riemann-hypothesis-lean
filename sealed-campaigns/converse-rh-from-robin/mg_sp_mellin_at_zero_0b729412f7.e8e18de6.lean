import Mathlib

theorem mg_sp_mellin_at_zero_0b729412f7 (n : ℕ) : ∑ d ∈ n.divisors, (d : ℝ) ^ (0 : ℝ) = (n.divisors.card : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
