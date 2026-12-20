import Mathlib

theorem mg_tsp_shift_im_55360e5190 (z : ℂ) (c : ℝ) : (z + (c:ℂ)).im = z.im := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
