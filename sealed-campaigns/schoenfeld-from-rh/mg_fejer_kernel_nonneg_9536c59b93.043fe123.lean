import Mathlib

theorem mg_fejer_kernel_nonneg_9536c59b93 (N : ℕ) (x : ℝ) : 0 ≤ (Real.sin (N * x / 4)) ^ 2 / (N * (Real.sin (x / 2)) ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
