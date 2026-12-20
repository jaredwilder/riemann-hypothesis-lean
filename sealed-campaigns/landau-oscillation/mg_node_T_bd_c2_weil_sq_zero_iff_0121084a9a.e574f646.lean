import Mathlib

theorem mg_node_T_bd_c2_weil_sq_zero_iff_0121084a9a (a : ℝ) : a ^ 2 = 0 ↔ a = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
