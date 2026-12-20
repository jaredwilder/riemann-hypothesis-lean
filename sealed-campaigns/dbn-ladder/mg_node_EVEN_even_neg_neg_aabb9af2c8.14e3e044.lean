import Mathlib

theorem mg_node_EVEN_even_neg_neg_aabb9af2c8 (lam : ℝ) (z : ℂ) : dbH lam (-(-z)) = dbH lam z := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
