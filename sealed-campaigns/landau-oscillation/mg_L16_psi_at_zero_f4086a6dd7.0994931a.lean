import Mathlib

theorem mg_L16_psi_at_zero_f4086a6dd7  : ∑ n ∈ Finset.range (⌊(0 : ℝ)⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
