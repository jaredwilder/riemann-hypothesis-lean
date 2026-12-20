import Mathlib

theorem mg_node_T_tsp_real_scalar_im_7659d6356e (c : ℝ) (z : ℂ) : (((c:ℝ):ℂ) * z).im = c * z.im := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
