import Mathlib

theorem mg_node_T_rpos_pi_sq_exp_pos_c4b3c26a11 (u : ℝ) : 0 < 2 * Real.pi^2 * Real.exp (9*u) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
