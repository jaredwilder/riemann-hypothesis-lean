import Mathlib

theorem mg_node_T_tsp_conj_im_deba9e15c9 (z : ℂ) : ((starRingEnd ℂ) z).im = -z.im := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
