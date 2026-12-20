import Mathlib

theorem mg_node_T_sin_sq_nonneg_gap_gap_z_d797c6adcf (t : ℝ) (ht : t = 0) : 1 - Real.cos t ^ 2 = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
