import Mathlib

theorem mg_L03_floor_nonneg_1d47763978  : ∀ x : ℝ, 0 ≤ x → 0 ≤ ⌊x⌋₊ := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
