import Mathlib

theorem mg_L08_quad_abs_ddb061dccc  : ∀ x : ℝ, 0 ≤ |x ^ 2 - 2 * x + 1| := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
