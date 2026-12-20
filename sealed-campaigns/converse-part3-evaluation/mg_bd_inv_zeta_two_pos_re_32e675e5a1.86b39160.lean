import Mathlib

theorem mg_bd_inv_zeta_two_pos_re_32e675e5a1  : (0 : ℝ) < Real.pi ^ 4 / 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
