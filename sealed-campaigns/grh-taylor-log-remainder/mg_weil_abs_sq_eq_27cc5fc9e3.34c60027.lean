import Mathlib

theorem mg_weil_abs_sq_eq_27cc5fc9e3 (x : ℝ) : |x| ^ 2 = x ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
