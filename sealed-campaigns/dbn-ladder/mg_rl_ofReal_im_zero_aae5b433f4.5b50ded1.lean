import Mathlib

theorem mg_rl_ofReal_im_zero_aae5b433f4 (t : ℝ) : ((t:ℝ):ℂ).im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
