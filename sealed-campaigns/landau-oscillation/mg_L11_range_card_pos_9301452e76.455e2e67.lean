import Mathlib

theorem mg_L11_range_card_pos_9301452e76  : ∀ x : ℝ, 0 ≤ x → 1 ≤ (Finset.range (⌊x⌋₊ + 1)).card := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
