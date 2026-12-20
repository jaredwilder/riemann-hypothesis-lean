import Mathlib

theorem mg_lag_exp_harmonic_one_ge_128bec0a5b  : (1 : ℝ) ≤ Real.exp ((harmonic 1 : ℚ) : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
