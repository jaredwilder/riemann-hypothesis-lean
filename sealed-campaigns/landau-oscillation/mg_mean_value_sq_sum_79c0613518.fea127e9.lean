import Mathlib

theorem mg_mean_value_sq_sum_79c0613518 (a b : ℝ) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
