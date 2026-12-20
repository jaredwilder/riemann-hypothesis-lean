import Mathlib

theorem mg_even_max_nonneg_29eefc330b (lam : ℝ) : 0 ≤ max 0 (1 - 1 * lam) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
