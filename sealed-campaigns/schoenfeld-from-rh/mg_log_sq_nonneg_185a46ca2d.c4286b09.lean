import Mathlib

theorem mg_log_sq_nonneg_185a46ca2d (x : ℝ) : 0 ≤ (Real.log x)^4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
