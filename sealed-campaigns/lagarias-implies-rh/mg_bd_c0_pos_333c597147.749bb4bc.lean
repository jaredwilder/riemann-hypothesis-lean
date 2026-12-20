import Mathlib

theorem mg_bd_c0_pos_333c597147  : 0 < 1 / (Real.pi^2/6) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
