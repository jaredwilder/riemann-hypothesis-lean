import Mathlib

theorem mg_L07_quad_square_5e105fa516  : ∀ x : ℝ, 0 ≤ (x ^ 4 - 2 * x + 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
