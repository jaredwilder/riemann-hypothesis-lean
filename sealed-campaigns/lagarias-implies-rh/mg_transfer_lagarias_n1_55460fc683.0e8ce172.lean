import Mathlib

theorem mg_transfer_lagarias_n1_55460fc683  : ((∑ d ∈ (1:ℕ).divisors, d : ℕ) : ℝ) ≤ (1:ℝ) + Real.exp 1 * Real.log 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
