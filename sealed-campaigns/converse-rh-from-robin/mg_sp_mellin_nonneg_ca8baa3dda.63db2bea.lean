import Mathlib

theorem mg_sp_mellin_nonneg_ca8baa3dda (n : ℕ) (s : ℝ) : 0 ≤ ∑ d ∈ n.divisors, (d : ℝ) ^ s := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
