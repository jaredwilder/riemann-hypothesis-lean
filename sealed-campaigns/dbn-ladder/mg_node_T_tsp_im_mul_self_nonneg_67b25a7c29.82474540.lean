import Mathlib

theorem mg_node_T_tsp_im_mul_self_nonneg_67b25a7c29 (z : ℂ) : 0 ≤ z.im * z.im := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
