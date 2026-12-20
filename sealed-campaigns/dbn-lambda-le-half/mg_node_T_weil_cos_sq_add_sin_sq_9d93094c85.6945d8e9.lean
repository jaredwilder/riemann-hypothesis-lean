import Mathlib

theorem mg_node_T_weil_cos_sq_add_sin_sq_9d93094c85 (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
