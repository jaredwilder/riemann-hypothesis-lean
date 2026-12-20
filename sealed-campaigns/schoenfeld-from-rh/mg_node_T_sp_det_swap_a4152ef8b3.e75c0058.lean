import Mathlib

theorem mg_node_T_sp_det_swap_a4152ef8b3  : Matrix.det !![(0 : ℝ), 1; 1, 0] = -1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
