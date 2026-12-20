import Mathlib

theorem mg_lagarias_rhs_one_d7f1cbd135  : ((∑ d ∈ (1:ℕ).divisors, d : ℕ) : ℝ) ≤ (∑ k ∈ Finset.Icc (1:ℕ) 1, (1:ℝ)/(k:ℝ)) + Real.exp (∑ k ∈ Finset.Icc (1:ℕ) 1, (1:ℝ)/(k:ℝ)) * Real.log (∑ k ∈ Finset.Icc (1:ℕ) 1, (1:ℝ)/(k:ℝ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
