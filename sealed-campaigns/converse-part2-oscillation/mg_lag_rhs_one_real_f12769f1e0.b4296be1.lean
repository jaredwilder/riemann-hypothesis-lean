import Mathlib

theorem mg_lag_rhs_one_real_f12769f1e0  : (1 : ℝ) ≤ ((harmonic 1 : ℚ) : ℝ) + Real.exp ((harmonic 1 : ℚ) : ℝ) * Real.log ((harmonic 1 : ℚ) : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
