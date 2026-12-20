import Mathlib

theorem mg_divisor_one_2ca3169a58 (n : ℕ) (hn : 0 < n) : 1 ∈ n.divisors := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
