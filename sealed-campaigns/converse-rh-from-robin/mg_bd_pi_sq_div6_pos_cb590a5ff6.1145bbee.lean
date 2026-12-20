import Mathlib

theorem mg_bd_pi_sq_div6_pos_cb590a5ff6  : 0 < Real.pi ^ 2 / 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
