import Mathlib

theorem mg_L07_quad_square_85e1b31dc5  : ∀ x : ℝ, 0 ≤ (x ^ 1 - 1 * x + 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
