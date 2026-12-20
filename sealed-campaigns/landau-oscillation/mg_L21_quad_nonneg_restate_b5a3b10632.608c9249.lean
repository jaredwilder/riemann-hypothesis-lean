import Mathlib

theorem mg_L21_quad_nonneg_restate_b5a3b10632  : ∀ x : ℝ, 0 ≤ x ^ 2 - 1 * x + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
