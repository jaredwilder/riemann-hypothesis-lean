import Mathlib

theorem mg_box_sq_re_im_nonneg_62e7816b7b (s : ℂ) : 0 ≤ s.re ^ 2 + s.im ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
