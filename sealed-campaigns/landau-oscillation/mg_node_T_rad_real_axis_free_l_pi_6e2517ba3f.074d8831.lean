import Mathlib

theorem mg_node_T_rad_real_axis_free_l_pi_6e2517ba3f  : (0 : ℝ) < Real.pi / 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
