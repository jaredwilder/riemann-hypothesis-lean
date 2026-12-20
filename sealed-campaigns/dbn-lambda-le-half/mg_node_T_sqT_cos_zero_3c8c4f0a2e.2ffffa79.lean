import Mathlib

theorem mg_node_T_sqT_cos_zero_3c8c4f0a2e (z : ℂ) : Complex.cos (z * ((0:ℝ):ℂ)) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
