import Mathlib

theorem mg_h0_sq_of_abs_le_52c1a71b98 (y : ℝ) (h : |y| ≤ 1) : y ^ 2 ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
