import Mathlib

theorem mg_binom_sum_nonneg_ccbeeb877a  : ∀ n : ℕ, (0 : ℤ) ≤ ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
