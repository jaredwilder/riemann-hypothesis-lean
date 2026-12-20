import Mathlib

theorem mg_lag_sigma_bounded_3n_small_c5a4021cb7  : ∀ n ∈ Finset.Icc 1 59, ∑ d ∈ n.divisors, d < 3 * n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
