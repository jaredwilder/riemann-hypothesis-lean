import Mathlib

theorem mg_weil_cos_sq_square_02f3223f6c (t : ℝ) : 0 ≤ (1 + Real.cos t) ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
