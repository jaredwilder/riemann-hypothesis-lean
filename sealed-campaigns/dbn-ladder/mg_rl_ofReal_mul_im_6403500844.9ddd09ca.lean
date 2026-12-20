import Mathlib

theorem mg_rl_ofReal_mul_im_6403500844 (a b : ℝ) : ((a:ℂ) * (b:ℂ)).im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
