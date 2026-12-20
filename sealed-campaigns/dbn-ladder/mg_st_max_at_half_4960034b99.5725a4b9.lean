import Mathlib

theorem mg_st_max_at_half_4960034b99  : max 0 (1 - 4 * ((1:ℝ) / 4)) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
