import Mathlib

theorem mg_lag_rhs_at_one_a0ad39e8d9  : ((∑ d ∈ Nat.divisors 1, d : ℕ) : ℝ) ≤ ((harmonic 1 : ℚ) : ℝ) + Real.exp ((harmonic 1 : ℚ) : ℝ) * Real.log ((harmonic 1 : ℚ) : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
