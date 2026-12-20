import Mathlib

theorem mg_L11_quad_plus_sq_84d48a87aa  : ∀ x : ℝ, 0 ≤ x ^ 1 - 1 * x + 1 + x ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
