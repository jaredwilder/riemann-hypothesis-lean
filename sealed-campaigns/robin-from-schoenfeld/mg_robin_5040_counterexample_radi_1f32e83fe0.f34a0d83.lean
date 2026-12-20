import Mathlib

theorem mg_robin_5040_counterexample_radi_1f32e83fe0  : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2520 ∧ Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) < ((∑ d ∈ n.divisors, d : ℕ) : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
