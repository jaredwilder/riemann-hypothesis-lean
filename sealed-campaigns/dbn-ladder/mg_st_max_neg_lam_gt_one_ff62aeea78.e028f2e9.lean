import Mathlib

theorem mg_st_max_neg_lam_gt_one_ff62aeea78 (lam : ℝ) (h : lam < 0) : 1 < max 0 (1 - 2 * lam) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
