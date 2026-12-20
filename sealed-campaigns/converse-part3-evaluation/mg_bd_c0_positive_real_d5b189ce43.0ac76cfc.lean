import Mathlib

theorem mg_bd_c0_positive_real_d5b189ce43  : (0 : ℝ) < 6 / Real.pi ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
