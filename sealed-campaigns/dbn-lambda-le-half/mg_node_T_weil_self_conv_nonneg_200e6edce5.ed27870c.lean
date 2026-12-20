import Mathlib

theorem mg_node_T_weil_self_conv_nonneg_200e6edce5 (f : ℝ → ℝ) (x : ℝ) : 0 ≤ f x * f x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
