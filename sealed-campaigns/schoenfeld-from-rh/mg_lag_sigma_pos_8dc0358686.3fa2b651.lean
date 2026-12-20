import Mathlib

theorem mg_lag_sigma_pos_8dc0358686 (n : ℕ) (hn : 0 < n) : 0 < ArithmeticFunction.sigma 1 n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
