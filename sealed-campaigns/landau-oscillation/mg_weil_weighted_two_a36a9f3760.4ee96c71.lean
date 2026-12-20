import Mathlib

theorem mg_weil_weighted_two_a36a9f3760 (w1 w2 a1 a2 : ℝ) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) : 0 ≤ w1 * a1 ^ 2 + w2 * a2 ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
