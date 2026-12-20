import Mathlib

theorem mg_node_T_zeta_two_ne_zero_zeta2__8a414830ce  : riemannZeta 2 ≠ 0 → riemannZeta 2 * (1 / riemannZeta 2) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
