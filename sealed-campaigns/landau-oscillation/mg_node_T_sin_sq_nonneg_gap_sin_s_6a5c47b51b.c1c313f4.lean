import Mathlib

theorem mg_node_T_sin_sq_nonneg_gap_sin_s_6a5c47b51b (t : ℝ) : 0 ≤ Real.sin t ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
