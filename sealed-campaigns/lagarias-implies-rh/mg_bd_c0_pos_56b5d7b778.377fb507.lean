import Mathlib

theorem mg_bd_c0_pos_56b5d7b778  : 0 < 1 / (Real.pi^2/12) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
