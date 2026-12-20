import Mathlib

theorem mg_lag_sigma_prime_a2f6629016 (p : ℕ) (hp : p.Prime) : ∑ d ∈ p.divisors, d = p + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
