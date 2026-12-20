import Mathlib

theorem mg_node_T_sp_det_diag_ne_zero_ebf0e32ee3 (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : Matrix.det (Matrix.diagonal ![a, b]) ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
