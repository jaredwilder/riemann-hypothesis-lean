import Mathlib

theorem mg_node_T_tsp_im_mul_I_adc3205632 (z : ℂ) : (z * Complex.I).im = z.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
