import Mathlib

theorem mg_weil_sq_diff_nonneg_fae54afde3 (a b : ℝ) : 0 ≤ (a - b) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
