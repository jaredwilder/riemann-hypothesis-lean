import Mathlib

theorem mg_an_numer_nonneg_85429257b0 (x : ℝ) : 0 ≤ Real.sqrt x * Real.log x ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
