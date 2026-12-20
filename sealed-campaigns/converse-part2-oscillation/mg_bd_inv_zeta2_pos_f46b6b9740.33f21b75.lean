import Mathlib

theorem mg_bd_inv_zeta2_pos_f46b6b9740  : (0:ℝ) < 6 / Real.pi ^ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
