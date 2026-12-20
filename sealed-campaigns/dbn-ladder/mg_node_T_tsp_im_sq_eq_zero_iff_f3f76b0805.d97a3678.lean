import Mathlib

theorem mg_node_T_tsp_im_sq_eq_zero_iff_f3f76b0805 (z : ℂ) : z.im ^ 2 = 0 ↔ z.im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
