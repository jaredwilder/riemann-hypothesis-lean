import Mathlib

theorem mg_weil_robin_le_uniform_a8aab65fba (hRobin : ∀ n : ℕ, 5041 ≤ n → ((∑ d ∈ n.divisors, d : ℕ) : ℝ) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)) : ∀ n : ℕ, 5041 ≤ n → ((∑ d ∈ n.divisors, d : ℕ) : ℝ) ≤ Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
