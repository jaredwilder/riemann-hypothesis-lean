import Mathlib

theorem mg_L09_psi_range_one_5e88532f3e  : (0 : ℝ) ≤ ∑ n ∈ Finset.range 1, (ArithmeticFunction.vonMangoldt n : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
