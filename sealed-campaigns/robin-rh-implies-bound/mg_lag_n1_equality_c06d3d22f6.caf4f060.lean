import Mathlib

theorem mg_lag_n1_equality_c06d3d22f6  : ((∑ d ∈ (1:ℕ).divisors, d : ℕ) : ℝ) ≤ (∑ i ∈ Finset.range 1, 1/((i:ℝ)+1)) + Real.exp (∑ i ∈ Finset.range 1, 1/((i:ℝ)+1)) * Real.log (∑ i ∈ Finset.range 1, 1/((i:ℝ)+1)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
