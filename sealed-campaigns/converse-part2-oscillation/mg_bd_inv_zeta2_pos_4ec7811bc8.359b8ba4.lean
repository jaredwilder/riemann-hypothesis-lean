import Mathlib

theorem mg_bd_inv_zeta2_pos_4ec7811bc8  : (0:ℝ) < 6 / Real.pi ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
