import Mathlib

theorem mg_node_STRIP_st_max_at_lam0_4b0a342764  : max 0 (1 - 2 * (0:ℝ)) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
