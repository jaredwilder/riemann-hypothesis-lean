import Mathlib

theorem mg_lag_one_mem_divisors_722fa59de1 (n : ℕ) (hn : 1 ≤ n) : 1 ∈ n.divisors := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
