import Mathlib

theorem mg_lag_sigma_two_pow_five_3ecf149030  : (∑ d ∈ Nat.divisors 32, d) = 63 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
