import Mathlib

theorem mg_h0_sq_of_abs_le_17e4dd7d83 (y : ℝ) (h : |y| ≤ 1) : y ^ 1 ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
