import Mathlib

theorem mg_node_T_sin_sq_nonneg_gap_weil__f36eed1bbc (x : ℝ) : 0 ≤ (x - 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
