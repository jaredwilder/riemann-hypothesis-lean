import Mathlib

theorem mg_L05_quad_scaled_c8883ef0ac  : ∀ x : ℝ, 0 ≤ 8 * x ^ 1 - 8 * x + 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
