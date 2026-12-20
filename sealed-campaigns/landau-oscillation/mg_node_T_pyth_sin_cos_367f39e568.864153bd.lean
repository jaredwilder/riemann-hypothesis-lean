import Mathlib

theorem mg_node_T_pyth_sin_cos_367f39e568 (t : ℝ) : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
