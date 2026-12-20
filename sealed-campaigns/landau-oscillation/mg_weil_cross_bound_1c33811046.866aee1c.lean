import Mathlib

theorem mg_weil_cross_bound_1c33811046 (a b : ℝ) : 1 * a * b ≤ a ^ 2 + b ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
