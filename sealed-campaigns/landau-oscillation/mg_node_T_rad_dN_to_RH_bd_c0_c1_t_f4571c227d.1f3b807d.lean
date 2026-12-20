import Mathlib

theorem mg_node_T_rad_dN_to_RH_bd_c0_c1_t_f4571c227d  : ((1 : ℝ) / (Real.pi ^ 2 / 6) - 1 / (Real.pi ^ 4 / 90)) = (6 / Real.pi ^ 2) * (1 - 15 / Real.pi ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
