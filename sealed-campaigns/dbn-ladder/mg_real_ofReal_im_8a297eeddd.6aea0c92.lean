import Mathlib

theorem mg_real_ofReal_im_8a297eeddd (r : ℝ) : (r : ℂ).im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
