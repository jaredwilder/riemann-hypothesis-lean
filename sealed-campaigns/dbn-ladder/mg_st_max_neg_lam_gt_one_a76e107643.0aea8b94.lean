import Mathlib

theorem mg_st_max_neg_lam_gt_one_a76e107643 (lam : ℝ) (h : lam < 0) : 1 < max 0 (1 - 1 * lam) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
