import Mathlib

theorem mg_lag_sigma_sq_small_932b46f2a3  : ∀ n ∈ Finset.Icc 1 60, ∑ d ∈ n.divisors, d ≤ n * n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
