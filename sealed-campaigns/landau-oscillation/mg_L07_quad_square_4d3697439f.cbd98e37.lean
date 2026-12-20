import Mathlib

theorem mg_L07_quad_square_4d3697439f  : ∀ x : ℝ, 0 ≤ (x ^ 2 - 4 * x + 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
