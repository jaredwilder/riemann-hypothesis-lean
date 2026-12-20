import Mathlib

theorem mg_node_T_sqT_im_sub_re_5dff8ef2d5 (z : ℂ) : (z - (z.re : ℂ)).re = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
