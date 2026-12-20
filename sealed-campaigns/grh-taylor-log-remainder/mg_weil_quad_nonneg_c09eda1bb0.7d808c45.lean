import Mathlib

theorem mg_weil_quad_nonneg_c09eda1bb0 (x : ℝ) : 0 ≤ |x| ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
