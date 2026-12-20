import Mathlib

theorem mg_L08_quad_abs_b90fb4f09f  : ∀ x : ℝ, 0 ≤ |x ^ 4 - 4 * x + 1| := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
