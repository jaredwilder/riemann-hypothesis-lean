import Mathlib

theorem mg_node_H0STRIP_sqA_sq_le_one_iff_66ac8aa12b (t : ℝ) : t ^ 2 ≤ 1 ↔ |t| ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
