import Mathlib

theorem mg_L09_gap_half_e3595040b2  : (0 : ℝ) < 1 - 1 / 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
