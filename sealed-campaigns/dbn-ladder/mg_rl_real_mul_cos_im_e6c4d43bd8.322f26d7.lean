import Mathlib

theorem mg_rl_real_mul_cos_im_e6c4d43bd8 (a b : ℝ) : (((a * Real.cos b):ℝ):ℂ).im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
