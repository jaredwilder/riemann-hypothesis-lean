import Mathlib

theorem mg_node_T_lag_n1_equality_f804b66691  : ((ArithmeticFunction.sigma 1 1 : ℕ) : ℝ) = ((harmonic 1 : ℚ) : ℝ) + Real.exp ((harmonic 1 : ℚ) : ℝ) * Real.log ((harmonic 1 : ℚ) : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
