import Mathlib

theorem mg_node_EVEN_even_im_neg_ce98825df3 (w : ℂ) : (-w).im = -w.im := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
