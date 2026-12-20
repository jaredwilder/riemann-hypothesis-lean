import Mathlib

theorem mg_box_zeta_positive_real_point_340aac037a  : 0 < (Real.pi : ℝ) ^ 1 / 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
