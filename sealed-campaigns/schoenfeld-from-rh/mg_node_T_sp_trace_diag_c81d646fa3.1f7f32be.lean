import Mathlib

theorem mg_node_T_sp_trace_diag_c81d646fa3 (a b : ℝ) : Matrix.trace (Matrix.diagonal ![a, b]) = a + b := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
