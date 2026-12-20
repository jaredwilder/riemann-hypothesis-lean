import Mathlib

theorem mg_lag_exp_three_halves_lower_9b91e709b5  : (2 : ℝ) / 2 ≤ Real.exp (3 / 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
