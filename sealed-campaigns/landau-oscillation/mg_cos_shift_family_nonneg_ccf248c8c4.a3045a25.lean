import Mathlib

theorem mg_cos_shift_family_nonneg_ccf248c8c4  : ∀ n : ℕ, 0 ≤ 1 + Real.cos (n * (2 * Real.pi)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
