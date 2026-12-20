import Mathlib

theorem mg_sigma_prime_4f5fec6860 (p : ℕ) (hp : Nat.Prime p) : ∑ d ∈ p.divisors, d = p + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
