import Mathlib

theorem mg_L06_quad_identity_1c63ce1616  : ∀ x : ℝ, x ^ 2 - 2 * x + 1 = (x - 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
