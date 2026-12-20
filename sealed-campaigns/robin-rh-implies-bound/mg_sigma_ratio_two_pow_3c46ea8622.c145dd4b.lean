import Mathlib

theorem mg_sigma_ratio_two_pow_3c46ea8622 (k : ℕ) : ((∑ d ∈ (1 ^ k).divisors, d : ℕ) : ℝ) / ((1 : ℝ) ^ k) < 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
