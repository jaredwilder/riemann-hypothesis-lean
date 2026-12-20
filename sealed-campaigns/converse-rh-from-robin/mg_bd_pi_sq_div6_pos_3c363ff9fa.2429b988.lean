import Mathlib

theorem mg_bd_pi_sq_div6_pos_3c363ff9fa  : 0 < Real.pi ^ 2 / 6 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
