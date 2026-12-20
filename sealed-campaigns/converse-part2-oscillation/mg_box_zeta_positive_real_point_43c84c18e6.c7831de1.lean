import Mathlib

theorem mg_box_zeta_positive_real_point_43c84c18e6  : 0 < (Real.pi : ℝ) ^ 2 / 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
