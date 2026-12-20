import Mathlib

theorem mg_weil_abs_sq_real_95421b3586 (a : ℝ) : 0 ≤ |a| ^ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
