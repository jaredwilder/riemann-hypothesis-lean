import Mathlib

theorem mg_st_even_im_sq_606e0b7606 (z : ℂ) : (-z).im ^ 2 = z.im ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
