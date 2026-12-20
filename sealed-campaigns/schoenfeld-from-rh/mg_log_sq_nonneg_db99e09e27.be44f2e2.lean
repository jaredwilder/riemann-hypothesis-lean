import Mathlib

theorem mg_log_sq_nonneg_db99e09e27 (x : ℝ) : 0 ≤ (Real.log x)^2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
