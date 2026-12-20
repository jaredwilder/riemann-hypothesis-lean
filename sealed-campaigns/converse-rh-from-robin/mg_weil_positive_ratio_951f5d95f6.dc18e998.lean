import Mathlib

theorem mg_weil_positive_ratio_951f5d95f6  : ∀ x : ℝ, 0 < 1 + x ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
