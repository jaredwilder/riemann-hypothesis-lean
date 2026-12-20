import Mathlib

theorem mg_an_log_sq_nonneg_0801a0ee25 (x : ℝ) : 0 ≤ Real.log x ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
