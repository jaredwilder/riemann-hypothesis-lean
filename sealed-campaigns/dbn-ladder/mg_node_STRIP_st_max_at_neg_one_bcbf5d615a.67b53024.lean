import Mathlib

theorem mg_node_STRIP_st_max_at_neg_one_bcbf5d615a  : max 0 (1 - 2 * (-1:ℝ)) = 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
