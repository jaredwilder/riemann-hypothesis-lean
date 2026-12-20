import Mathlib

theorem mg_weil_abs_sq_real_62a6b787b6 (a : ℝ) : 0 ≤ |a| ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
