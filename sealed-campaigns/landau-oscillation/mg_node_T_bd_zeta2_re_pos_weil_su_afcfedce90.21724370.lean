import Mathlib

theorem mg_node_T_bd_zeta2_re_pos_weil_su_afcfedce90 (a b : ℝ) : 0 ≤ a ^ 2 + b ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
