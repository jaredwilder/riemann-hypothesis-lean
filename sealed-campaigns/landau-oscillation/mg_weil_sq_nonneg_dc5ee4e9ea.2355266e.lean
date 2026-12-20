import Mathlib

theorem mg_weil_sq_nonneg_dc5ee4e9ea (a : ℝ) : 0 ≤ a ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
