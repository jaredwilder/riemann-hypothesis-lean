import Mathlib

theorem mg_L15_floor_zero_98483c841b  : ⌊(0 : ℝ)⌋₊ = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
