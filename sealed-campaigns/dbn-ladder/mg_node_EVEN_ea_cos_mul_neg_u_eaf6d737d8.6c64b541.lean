import Mathlib

theorem mg_node_EVEN_ea_cos_mul_neg_u_eaf6d737d8 (z : ℂ) (u : ℝ) : Complex.cos (z * (-(u:ℂ))) = Complex.cos (z * (u:ℂ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
