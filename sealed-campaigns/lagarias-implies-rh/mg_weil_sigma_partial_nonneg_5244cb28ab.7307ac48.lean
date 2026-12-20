import Mathlib

theorem mg_weil_sigma_partial_nonneg_5244cb28ab (N : ℕ) (hN : 1 ≤ N) : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ((∑ d ∈ n.divisors, (d:ℝ)) / (n:ℝ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
