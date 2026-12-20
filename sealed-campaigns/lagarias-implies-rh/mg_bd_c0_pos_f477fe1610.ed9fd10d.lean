import Mathlib

theorem mg_bd_c0_pos_f477fe1610  : 0 < 1 / (Real.pi^4/6) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
