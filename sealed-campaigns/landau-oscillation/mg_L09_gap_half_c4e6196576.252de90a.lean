import Mathlib

theorem mg_L09_gap_half_c4e6196576  : (0 : ℝ) < 1 - 1 / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
