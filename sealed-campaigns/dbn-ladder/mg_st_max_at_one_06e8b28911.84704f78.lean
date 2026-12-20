import Mathlib

theorem mg_st_max_at_one_06e8b28911  : max 0 (1 - 2 * (1:ℝ)) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
