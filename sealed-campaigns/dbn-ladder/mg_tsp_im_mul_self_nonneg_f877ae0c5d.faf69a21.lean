import Mathlib

theorem mg_tsp_im_mul_self_nonneg_f877ae0c5d (z : ℂ) : 0 ≤ z.im * z.im := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
