import Mathlib

theorem mg_tsp_im_sq_nonneg_066dfb467a (z : ℂ) : 0 ≤ z.im ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
