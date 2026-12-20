import Mathlib

theorem mg_node_T_bd_zeta2_re_pos_weil_te_4beff6d3fa (f0 : ℝ) : 0 ≤ f0 * f0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
