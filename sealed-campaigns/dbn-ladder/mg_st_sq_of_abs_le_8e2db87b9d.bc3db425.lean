import Mathlib

theorem mg_st_sq_of_abs_le_8e2db87b9d (y B : ℝ) (h : |y| ≤ B) : y ^ 1 ≤ B ^ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
