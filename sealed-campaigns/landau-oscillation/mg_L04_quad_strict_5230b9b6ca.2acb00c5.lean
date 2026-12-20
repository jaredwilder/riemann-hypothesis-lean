import Mathlib

theorem mg_L04_quad_strict_5230b9b6ca  : ∀ x : ℝ, 0 < x ^ 2 - 2 * x + 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
