import Mathlib

theorem mg_node_T_mean_value_prod_amgm_li_501dd2e085 (a b : ℝ) : a * b ≤ a ^ 2 + b ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
