import Mathlib

theorem mg_gauss_weight_sq_nonneg_bafcd29e49 (x : ℝ) : 0 ≤ Real.exp (-x ^ 2) * (x - 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
