import Mathlib

theorem mg_node_EVEN_ev_cos_neg_mul_zero_fe4e0a4fd8 (z : ℂ) : Complex.cos (-z * (0:ℂ)) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
