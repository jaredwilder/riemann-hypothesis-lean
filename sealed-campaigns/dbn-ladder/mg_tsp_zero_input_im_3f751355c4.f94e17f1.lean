import Mathlib

theorem mg_tsp_zero_input_im_3f751355c4 (z : ℂ) (hz : z = 0) : z.im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
