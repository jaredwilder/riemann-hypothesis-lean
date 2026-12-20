import Mathlib

theorem mg_box_sq_re_im_nonneg_9f1af836c7 (s : ℂ) : 0 ≤ s.re ^ 4 + s.im ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
