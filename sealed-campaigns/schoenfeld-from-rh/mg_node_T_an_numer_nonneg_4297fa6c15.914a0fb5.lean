import Mathlib

theorem mg_node_T_an_numer_nonneg_4297fa6c15 (x : ℝ) : 0 ≤ Real.sqrt x * Real.log x ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
