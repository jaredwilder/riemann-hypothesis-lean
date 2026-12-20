import Mathlib

theorem mg_node_T_sp_det_diag_e5ce55f0cf (a b : ℝ) : Matrix.det (Matrix.diagonal ![a, b]) = a * b := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
