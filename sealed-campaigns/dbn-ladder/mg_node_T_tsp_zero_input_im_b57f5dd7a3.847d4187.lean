import Mathlib

theorem mg_node_T_tsp_zero_input_im_b57f5dd7a3 (z : ℂ) (hz : z = 0) : z.im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
