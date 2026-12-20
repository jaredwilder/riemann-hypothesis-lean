import Mathlib

theorem mg_lag_radical_bounded_core_3e4e62fe89  : ∀ n ∈ Finset.Icc 1 6, ∑ d ∈ n.divisors, d < 6 * n + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
