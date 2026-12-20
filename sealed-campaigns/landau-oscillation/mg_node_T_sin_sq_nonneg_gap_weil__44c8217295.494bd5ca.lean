import Mathlib

theorem mg_node_T_sin_sq_nonneg_gap_weil__44c8217295 (x y : ℝ) : 0 ≤ (x - 1) ^ 2 + (y - 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
