import Mathlib

theorem mg_L09_two_var_4be3d2395f  : ∀ a b : ℝ, 0 ≤ a ^ 2 - 1 * a * b + b ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
