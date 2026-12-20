import Mathlib

theorem mg_sp_mellin_at_one_5fe6269fe6 (n : ℕ) : ∑ d ∈ n.divisors, (d : ℝ) ^ (1 : ℝ) = ((∑ d ∈ n.divisors, d : ℕ) : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
