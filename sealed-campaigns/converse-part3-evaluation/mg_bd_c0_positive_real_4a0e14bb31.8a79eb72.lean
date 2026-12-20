import Mathlib

theorem mg_bd_c0_positive_real_4a0e14bb31  : (0 : ℝ) < 12 / Real.pi ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
