import Mathlib

theorem mg_st_max_le_one_521ec1f9e4 (lam : ℝ) (h : 0 ≤ lam) : max 0 (1 - 4 * lam) ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
