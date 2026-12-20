import Mathlib

theorem mg_node_T_lag_sigma_six_0c101609a9  : ∑ d ∈ Nat.divisors 6, d = 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
