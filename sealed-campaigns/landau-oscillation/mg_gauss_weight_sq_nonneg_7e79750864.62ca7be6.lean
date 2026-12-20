import Mathlib

theorem mg_gauss_weight_sq_nonneg_7e79750864 (x : ℝ) : 0 ≤ Real.exp (-x ^ 4) * (x - 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
