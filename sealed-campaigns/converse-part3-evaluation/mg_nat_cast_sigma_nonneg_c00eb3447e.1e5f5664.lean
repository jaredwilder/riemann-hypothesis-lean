import Mathlib

theorem mg_nat_cast_sigma_nonneg_c00eb3447e (n : ℕ) : (0 : ℝ) ≤ ((∑ d ∈ n.divisors, d : ℕ) : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
