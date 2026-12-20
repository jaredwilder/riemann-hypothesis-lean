import Mathlib

theorem mg_coeff_c0_pos_sign_825fa6f5af  : (0 : ℝ) < 1 / (Real.pi ^ 1 / 3) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
