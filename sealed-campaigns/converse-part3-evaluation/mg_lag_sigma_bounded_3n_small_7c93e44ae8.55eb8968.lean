import Mathlib

theorem mg_lag_sigma_bounded_3n_small_7c93e44ae8  : ∀ n ∈ Finset.Icc 1 59, ∑ d ∈ n.divisors, d < 6 * n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
