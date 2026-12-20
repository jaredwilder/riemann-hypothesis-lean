import Mathlib

theorem mg_node_T_bd_zeta2_re_pos_weil_we_3413735706 (w1 w2 x1 x2 : ℝ) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) : 0 ≤ w1 * x1 ^ 2 + w2 * x2 ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
