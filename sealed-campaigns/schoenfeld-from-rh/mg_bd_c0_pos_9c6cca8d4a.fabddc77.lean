import Mathlib

theorem mg_bd_c0_pos_9c6cca8d4a  : 0 < 6 / (Real.pi) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
