import Mathlib

theorem mg_lag_sigma_prime_pow_5700680f1d (p k : ℕ) (hp : p.Prime) : ∑ d ∈ (p ^ k).divisors, d = ∑ j ∈ Finset.range (k + 1), p ^ j := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
