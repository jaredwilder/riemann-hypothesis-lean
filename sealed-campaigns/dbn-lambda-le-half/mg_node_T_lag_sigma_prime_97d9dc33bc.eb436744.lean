import Mathlib

theorem mg_node_T_lag_sigma_prime_97d9dc33bc (p : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors p, d = p + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
