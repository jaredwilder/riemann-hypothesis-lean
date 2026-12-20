import Mathlib

theorem mg_node_T_tsp_conj_im_zero_iff_f76ec357fc (z : ℂ) : ((starRingEnd ℂ) z).im = 0 ↔ z.im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
