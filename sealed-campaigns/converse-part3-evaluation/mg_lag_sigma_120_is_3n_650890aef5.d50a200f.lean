import Mathlib

theorem mg_lag_sigma_120_is_3n_650890aef5  : (∑ d ∈ Nat.divisors 120, d) = 3 * 120 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
