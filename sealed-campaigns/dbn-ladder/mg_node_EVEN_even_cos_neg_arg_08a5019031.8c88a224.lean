import Mathlib

theorem mg_node_EVEN_even_cos_neg_arg_08a5019031 (w : ℂ) : Complex.cos (-w) = Complex.cos w := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
