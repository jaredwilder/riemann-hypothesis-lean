import Mathlib

theorem mg_w_sq_nonneg_9487815c7c  : ∀ a : ℝ, 0 ≤ a ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
