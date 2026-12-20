import Mathlib

theorem mg_L06_range_card_c03c6043b5  : ∀ x : ℝ, (Finset.range (⌊x⌋₊ + 1)).card = ⌊x⌋₊ + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
