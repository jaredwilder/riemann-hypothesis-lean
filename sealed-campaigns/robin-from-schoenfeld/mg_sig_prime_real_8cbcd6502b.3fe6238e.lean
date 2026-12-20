import Mathlib

theorem mg_sig_prime_real_8cbcd6502b (p : ℕ) (hp : p.Prime) : ((∑ d ∈ p.divisors, d : ℕ) : ℝ) = (p : ℝ) + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
