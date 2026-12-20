import Mathlib

theorem mg_sigma_prime_pow_1c6fa628ec (p k : ℕ) (hp : Nat.Prime p) : ∑ d ∈ (p^k).divisors, d = ∑ i ∈ Finset.range (k+1), p^i := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
