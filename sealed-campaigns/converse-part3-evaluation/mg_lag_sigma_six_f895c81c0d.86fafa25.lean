import Mathlib

theorem mg_lag_sigma_six_f895c81c0d  : (∑ d ∈ Nat.divisors 6, d) = 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
