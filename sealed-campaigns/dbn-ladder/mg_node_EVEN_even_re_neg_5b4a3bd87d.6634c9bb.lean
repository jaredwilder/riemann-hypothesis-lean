import Mathlib

theorem mg_node_EVEN_even_re_neg_5b4a3bd87d (w : ℂ) : (-w).re = -w.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
