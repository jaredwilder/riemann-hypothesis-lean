import Mathlib

theorem mg_w_sq_nonneg_ad95d5f5ed  : ∀ a : ℝ, 0 ≤ a ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
