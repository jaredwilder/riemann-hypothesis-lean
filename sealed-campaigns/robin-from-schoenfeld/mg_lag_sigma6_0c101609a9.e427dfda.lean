import Mathlib

theorem mg_lag_sigma6_0c101609a9  : ∑ d ∈ Nat.divisors 6, d = 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
