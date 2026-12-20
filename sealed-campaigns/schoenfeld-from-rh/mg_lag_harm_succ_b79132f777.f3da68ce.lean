import Mathlib

theorem mg_lag_harm_succ_b79132f777 (n : ℕ) : ((harmonic (n + 1) : ℚ) : ℝ) = ((harmonic n : ℚ) : ℝ) + 1 / ((n : ℝ) + 1) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
