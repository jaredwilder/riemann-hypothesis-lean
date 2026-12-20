import Mathlib

theorem mg_weil_pd_2x2_explicit_81a7b714d1 (a b : ℝ) : 0 ≤ 4 * a ^ 2 - 2 * a * b + b ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
