import Mathlib

theorem mg_coeff_c0_pos_sign_73ea968e10  : (0 : ℝ) < 1 / (Real.pi ^ 2 / 6) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
