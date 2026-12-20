import Mathlib

theorem mg_L18_linear_lower_be569129b8  : ∀ x : ℝ, 1 * x - 1 ≤ x ^ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
