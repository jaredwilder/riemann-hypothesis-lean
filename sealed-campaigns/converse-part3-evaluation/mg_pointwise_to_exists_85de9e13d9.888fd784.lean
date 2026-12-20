import Mathlib

theorem mg_pointwise_to_exists_85de9e13d9 (n : ℕ) (hn : 5041 ≤ n) (h : Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) ≤ ((∑ d ∈ n.divisors, d : ℕ) : ℝ)) : ∃ m : ℕ, 5041 ≤ m ∧ Real.exp Real.eulerMascheroniConstant * m * Real.log (Real.log m) ≤ ((∑ d ∈ m.divisors, d : ℕ) : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
