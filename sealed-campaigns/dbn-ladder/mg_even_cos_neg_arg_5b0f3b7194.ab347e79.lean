import Mathlib

theorem mg_even_cos_neg_arg_5b0f3b7194 (w : ℂ) : Complex.cos (-w) = Complex.cos w := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
