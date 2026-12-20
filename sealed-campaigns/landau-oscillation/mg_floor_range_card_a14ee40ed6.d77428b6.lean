import Mathlib

theorem mg_floor_range_card_a14ee40ed6 (x : ℝ) (hx : 0 ≤ x) : (Finset.range (⌊x⌋₊ + 1)).card = ⌊x⌋₊ + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
