import Mathlib

theorem mg_node_EVEN_ev_cos_neg_mul_neg_08df111c9c (z u : ℂ) : Complex.cos (-z * (-u)) = Complex.cos (z * u) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
