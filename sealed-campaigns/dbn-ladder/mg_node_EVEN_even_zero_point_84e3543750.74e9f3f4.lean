import Mathlib

theorem mg_node_EVEN_even_zero_point_84e3543750 (lam : ℝ) : dbH lam (-0) = dbH lam 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
