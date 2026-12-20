import Mathlib

theorem mg_coeff_c0_pos_sign_4f019e9cfc  : (0 : ℝ) < 1 / (Real.pi ^ 4 / 12) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
