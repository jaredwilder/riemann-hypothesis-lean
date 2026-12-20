import Mathlib

theorem mg_an_prime_count_nonneg_c9e831c419 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ ((Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1))).card : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
