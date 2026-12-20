import Mathlib

theorem mg_node_T_sp_trace_one2_59e03bd010  : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
