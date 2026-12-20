import Mathlib

theorem mg_L19_floor_cast_nonneg_06d48a91dc  : ∀ x : ℝ, 0 ≤ x → (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
