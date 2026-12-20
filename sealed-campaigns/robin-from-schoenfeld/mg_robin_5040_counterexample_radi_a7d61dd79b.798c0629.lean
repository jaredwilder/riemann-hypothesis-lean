import Mathlib

theorem mg_robin_5040_counterexample_radi_a7d61dd79b  : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 5040 ∧ Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) < ((∑ d ∈ n.divisors, d : ℕ) : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
