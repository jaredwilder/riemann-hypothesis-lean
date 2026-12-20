import Mathlib

theorem mg_L17_succ_floor_nonneg_66d006ba99  : ∀ x : ℝ, 0 ≤ x → 0 ≤ ⌊x⌋₊ + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
