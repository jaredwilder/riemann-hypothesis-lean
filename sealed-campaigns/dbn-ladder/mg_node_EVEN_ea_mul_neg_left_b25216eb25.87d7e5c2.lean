import Mathlib

theorem mg_node_EVEN_ea_mul_neg_left_b25216eb25 (z : ℂ) (u : ℝ) : -z * (u:ℂ) = -((z:ℂ) * (u:ℂ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
