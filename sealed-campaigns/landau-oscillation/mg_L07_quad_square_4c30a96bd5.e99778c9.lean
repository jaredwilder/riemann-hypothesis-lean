import Mathlib

theorem mg_L07_quad_square_4c30a96bd5  : ∀ x : ℝ, 0 ≤ (x ^ 2 - 1 * x + 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
