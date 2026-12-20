import Mathlib

theorem mg_pythag_trig_49852ee6a5 (x : ℝ) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
