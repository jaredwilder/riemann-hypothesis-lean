import Mathlib

theorem mg_L18_linear_lower_37cb872d85  : ∀ x : ℝ, 1 * x - 1 ≤ x ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
