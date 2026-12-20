import Mathlib

theorem mg_node_STRIP_st_max_le_one_d3f6c1cfd8 (lam : ℝ) (h : 0 ≤ lam) : max 0 (1 - 2 * lam) ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
