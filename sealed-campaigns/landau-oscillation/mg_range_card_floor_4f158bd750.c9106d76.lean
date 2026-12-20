import Mathlib

theorem mg_range_card_floor_4f158bd750 (x : ℝ) : (Finset.range (⌊x⌋₊ + 1)).card = ⌊x⌋₊ + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
