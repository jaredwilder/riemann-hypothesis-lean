import Mathlib

theorem mg_lag_radical_bounded_core_d3dbeb302b  : ∀ n ∈ Finset.Icc 1 24, ∑ d ∈ n.divisors, d < 3 * n + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
