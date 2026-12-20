import Mathlib

theorem mg_tsp_im_sq_eq_zero_iff_bb8a8f9a50 (z : ℂ) : z.im ^ 1 = 0 ↔ z.im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
