import Mathlib

theorem mg_tsp_re_add_im_78b0e1808a (z : ℂ) : z = (z.re:ℂ) + (z.im:ℂ) * Complex.I := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
