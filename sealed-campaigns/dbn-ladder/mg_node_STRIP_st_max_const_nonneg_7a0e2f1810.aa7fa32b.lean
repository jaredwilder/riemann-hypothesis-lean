import Mathlib

theorem mg_node_STRIP_st_max_const_nonneg_7a0e2f1810  : (0:ℝ) ≤ max 0 (1 - 2 * (1:ℝ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
