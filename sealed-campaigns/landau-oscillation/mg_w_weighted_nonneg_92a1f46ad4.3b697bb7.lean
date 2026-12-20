import Mathlib

theorem mg_w_weighted_nonneg_92a1f46ad4  : ∀ w a : ℝ, 0 ≤ w → 0 ≤ w * a ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
