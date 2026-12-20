import Mathlib

theorem mg_bd_inv_zeta2_pos_3c7b2d38e7  : (0:ℝ) < 12 / Real.pi ^ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
