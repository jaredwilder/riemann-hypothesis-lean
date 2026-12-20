import Mathlib

theorem mg_rpos_ofReal_im_zero_896e485dd7 (x : ℝ) : ((x:ℝ):ℂ).im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
