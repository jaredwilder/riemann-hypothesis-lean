import Mathlib

theorem mg_st_max_lt_one_above_half_7355a2b0be (lam : ℝ) (h : (1:ℝ) / 2 < lam) : max 0 (1 - 4 * lam) < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
