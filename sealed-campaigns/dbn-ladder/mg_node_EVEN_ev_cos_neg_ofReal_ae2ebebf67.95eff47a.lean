import Mathlib

theorem mg_node_EVEN_ev_cos_neg_ofReal_ae2ebebf67 (u : ℝ) : Complex.cos (-((u:ℝ):ℂ)) = Complex.cos ((u:ℝ):ℂ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
