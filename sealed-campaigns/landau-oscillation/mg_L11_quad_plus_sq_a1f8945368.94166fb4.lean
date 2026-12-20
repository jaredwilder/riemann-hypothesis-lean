import Mathlib

theorem mg_L11_quad_plus_sq_a1f8945368  : ∀ x : ℝ, 0 ≤ x ^ 1 - 2 * x + 1 + x ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
