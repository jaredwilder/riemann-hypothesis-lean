import Mathlib

theorem mg_lag_sigma_mul_two_bee3d7d818 (n : ℕ) (hn : 1 ≤ n) (hodd : n % 2 = 1) : ∑ d ∈ (1 * n).divisors, d ≥ ∑ d ∈ n.divisors, d := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
