import Mathlib

theorem mg_node_EVEN_even_cos_neg_mul_15cd7482fb (z u : ℂ) : Complex.cos (-z * u) = Complex.cos (z * u) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
