import Mathlib

theorem mg_weil_quad_nonneg_d50c505f3b (x : ℝ) : 0 ≤ |x| ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
