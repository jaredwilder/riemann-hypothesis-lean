import Mathlib

theorem mg_weil_mul_self_nonneg_494b8a3d2c  : ∀ a : ℝ, 0 ≤ a * a := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
