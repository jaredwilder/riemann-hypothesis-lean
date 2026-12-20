import Mathlib

theorem mg_node_T_lag_sigma_one_b78f6304da  : ∑ d ∈ Nat.divisors 1, d = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
