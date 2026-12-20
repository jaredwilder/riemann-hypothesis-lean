import Mathlib

theorem mg_h0_abs_le_one_of_sq_d065df3965 (y : ℝ) (h : y ^ 2 ≤ 1) : |y| ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
