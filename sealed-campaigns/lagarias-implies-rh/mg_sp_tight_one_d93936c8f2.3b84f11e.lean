import Mathlib

theorem mg_sp_tight_one_d93936c8f2  : ((∑ d ∈ (1:ℕ).divisors, d : ℕ) : ℝ) = (∑ k ∈ Finset.Icc (1:ℕ) 1, (1:ℝ)/(k:ℝ)) + Real.exp (∑ k ∈ Finset.Icc (1:ℕ) 1, (1:ℝ)/(k:ℝ)) * Real.log (∑ k ∈ Finset.Icc (1:ℕ) 1, (1:ℝ)/(k:ℝ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
