import Mathlib

theorem mg_weil_weighted_two_b8955efc07 (w1 w2 a1 a2 : ℝ) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) : 0 ≤ w1 * a1 ^ 4 + w2 * a2 ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
