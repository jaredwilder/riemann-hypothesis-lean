import Mathlib

theorem mg_prime_sigma_real_lem_4d6ea54767 (p : ℕ) (hp : p.Prime) : (p : ℝ) + 1 = ((∑ d ∈ p.divisors, d : ℕ) : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
