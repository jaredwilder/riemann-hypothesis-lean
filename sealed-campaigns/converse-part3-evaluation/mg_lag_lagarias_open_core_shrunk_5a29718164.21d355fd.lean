import Mathlib

theorem mg_lag_lagarias_open_core_shrunk_5a29718164  : ∀ n ∈ Finset.Icc 1 30, ∑ d ∈ n.divisors, d ≤ 5 * n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
