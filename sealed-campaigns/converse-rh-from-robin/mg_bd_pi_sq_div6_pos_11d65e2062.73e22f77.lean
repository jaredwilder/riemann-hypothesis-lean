import Mathlib

theorem mg_bd_pi_sq_div6_pos_11d65e2062  : 0 < Real.pi ^ 1 / 6 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
