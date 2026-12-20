import Mathlib

theorem mg_lg_ineq_n1_deea99537f  : ((ArithmeticFunction.sigma 1 1 : ℕ) : ℝ) ≤ (harmonic 1 : ℝ) + Real.exp (harmonic 1) * Real.log (harmonic 1) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
