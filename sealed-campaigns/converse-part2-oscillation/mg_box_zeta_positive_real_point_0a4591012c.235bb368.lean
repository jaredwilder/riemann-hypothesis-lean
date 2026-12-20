import Mathlib

theorem mg_box_zeta_positive_real_point_0a4591012c  : 0 < (Real.pi : ℝ) ^ 4 / 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
