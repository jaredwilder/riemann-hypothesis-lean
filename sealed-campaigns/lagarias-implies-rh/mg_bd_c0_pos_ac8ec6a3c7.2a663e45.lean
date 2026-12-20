import Mathlib

theorem mg_bd_c0_pos_ac8ec6a3c7  : 0 < 1 / (Real.pi^4/3) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
