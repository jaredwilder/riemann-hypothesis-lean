import Mathlib

theorem mg_node_T_tsp_im_sq_zero_802a418c2e (z : ℂ) (h : z.im ^ 2 = 0) : z.im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
