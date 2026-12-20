import Mathlib

theorem mg_L04_quad_strict_484df27a92  : ∀ x : ℝ, 0 < x ^ 2 - 1 * x + 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
