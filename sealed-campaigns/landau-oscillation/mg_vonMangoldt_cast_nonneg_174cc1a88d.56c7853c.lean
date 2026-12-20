import Mathlib

theorem mg_vonMangoldt_cast_nonneg_174cc1a88d (n : ℕ) : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
