import Mathlib

theorem mg_node_T_rpos_complex_cos_zero_e69f5c120c  : Complex.cos (0:ℂ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
