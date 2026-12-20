import Mathlib

theorem mg_tsp_lam_ne_zero_12d1bdc98c (lam : ℝ) (h : (1:ℝ)/2 ≤ lam) : lam ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
