import Mathlib

theorem mg_bd_c0_pos_78b04ad9d5  : 0 < 1 / (Real.pi^4/12) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
