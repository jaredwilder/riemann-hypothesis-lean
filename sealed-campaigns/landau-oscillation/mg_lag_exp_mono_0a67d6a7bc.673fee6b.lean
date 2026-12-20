import Mathlib

theorem mg_lag_exp_mono_0a67d6a7bc (x y : ℝ) (h : x ≤ y) : Real.exp x ≤ Real.exp y := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
