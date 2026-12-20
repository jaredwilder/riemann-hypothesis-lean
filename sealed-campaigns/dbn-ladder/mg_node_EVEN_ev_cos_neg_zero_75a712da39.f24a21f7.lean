import Mathlib

theorem mg_node_EVEN_ev_cos_neg_zero_75a712da39  : Complex.cos (-(0:ℂ)) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
