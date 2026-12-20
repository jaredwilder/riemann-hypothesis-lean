import Mathlib

theorem mg_lag_sigma_two_pow_five_ce39219ceb  : (∑ d ∈ Nat.divisors 16, d) = 31 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
