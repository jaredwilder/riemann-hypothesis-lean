import Mathlib

theorem mg_weil_det_2x2_pos_792c3dab44 (p r : ℝ) (hp : 0 < p) (hr : 0 < r) : 0 < p * r - (0 : ℝ) ^ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
