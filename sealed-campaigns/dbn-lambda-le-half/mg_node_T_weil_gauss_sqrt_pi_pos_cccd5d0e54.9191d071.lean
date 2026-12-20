import Mathlib

theorem mg_node_T_weil_gauss_sqrt_pi_pos_cccd5d0e54  : 0 < Real.sqrt Real.pi := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
