import Mathlib

theorem mg_lag_radical_bounded_core_40a29e01b9  : ∀ n ∈ Finset.Icc 1 24, ∑ d ∈ n.divisors, d < 6 * n + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
