import Mathlib

theorem mg_psi_partial_range_two_057963e332  : ∑ n ∈ Finset.range 1, (ArithmeticFunction.vonMangoldt n : ℝ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
