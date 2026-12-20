import Mathlib

theorem mg_st_im_zero_case_a41f2bd92d (lam : ℝ) (h : (1:ℝ) / 2 ≤ lam) (z : ℂ) (hz : z.im = 0) : z.im ^ 2 ≤ max 0 (1 - 1 * lam) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
