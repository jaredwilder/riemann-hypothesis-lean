import Mathlib

theorem mg_node_STRIP_st_max_at_half_18755bf79a  : max 0 (1 - 2 * ((1:ℝ) / 2)) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
