import Mathlib

theorem mg_L03_quad_shift_09b95b5d11  : ∀ x : ℝ, 0 ≤ x ^ 2 - 2 * x + 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
