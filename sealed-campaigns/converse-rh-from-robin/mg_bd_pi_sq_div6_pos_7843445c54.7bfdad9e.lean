import Mathlib

theorem mg_bd_pi_sq_div6_pos_7843445c54  : 0 < Real.pi ^ 4 / 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
