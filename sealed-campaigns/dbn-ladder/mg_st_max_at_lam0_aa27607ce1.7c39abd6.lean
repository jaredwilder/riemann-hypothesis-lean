import Mathlib

theorem mg_st_max_at_lam0_aa27607ce1  : max 0 (1 - 1 * (0:ℝ)) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
