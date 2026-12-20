import Mathlib

theorem mg_lag_sigma12_29699ced47  : ∑ d ∈ Nat.divisors 12, d = 28 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
