import Mathlib

theorem mg_L21_quad_nonneg_restate_c0aa56775e  : ∀ x : ℝ, 0 ≤ x ^ 1 - 1 * x + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
