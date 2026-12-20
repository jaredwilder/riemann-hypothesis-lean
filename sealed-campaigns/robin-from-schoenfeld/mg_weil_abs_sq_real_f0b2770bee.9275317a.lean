import Mathlib

theorem mg_weil_abs_sq_real_f0b2770bee (a : ℝ) : 0 ≤ |a| ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
