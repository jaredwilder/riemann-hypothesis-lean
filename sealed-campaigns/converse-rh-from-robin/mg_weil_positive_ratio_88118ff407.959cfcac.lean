import Mathlib

theorem mg_weil_positive_ratio_88118ff407  : ∀ x : ℝ, 0 < 1 + x ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
