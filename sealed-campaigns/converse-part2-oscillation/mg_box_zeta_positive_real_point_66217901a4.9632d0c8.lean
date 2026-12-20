import Mathlib

theorem mg_box_zeta_positive_real_point_66217901a4  : 0 < (Real.pi : ℝ) ^ 1 / 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
