import Mathlib

theorem mg_L03_quad_shift_9ef1a6e285  : ∀ x : ℝ, 0 ≤ x ^ 2 - 1 * x + 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
