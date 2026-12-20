import Mathlib

theorem mg_tsp_real_scalar_im_9af52d27d6 (c : ℝ) (z : ℂ) : (((c:ℝ):ℂ) * z).im = c * z.im := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
