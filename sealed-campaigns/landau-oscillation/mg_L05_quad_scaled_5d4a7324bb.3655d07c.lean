import Mathlib

theorem mg_L05_quad_scaled_5d4a7324bb  : ∀ x : ℝ, 0 ≤ 8 * x ^ 2 - 8 * x + 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
