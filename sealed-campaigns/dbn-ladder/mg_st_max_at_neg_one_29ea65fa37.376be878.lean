import Mathlib

theorem mg_st_max_at_neg_one_29ea65fa37  : max 0 (1 - 2 * (-1:ℝ)) = 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
