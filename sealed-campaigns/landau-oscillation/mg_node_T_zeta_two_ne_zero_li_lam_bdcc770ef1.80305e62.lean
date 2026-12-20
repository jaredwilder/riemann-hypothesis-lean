import Mathlib

theorem mg_node_T_zeta_two_ne_zero_li_lam_bdcc770ef1 (g L : ℝ) (hg : 0.57 < g) (hL : L < 2.54) : (0 : ℝ) < 1 + g / 2 - L / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
