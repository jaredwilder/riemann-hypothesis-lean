import Mathlib

theorem mg_weil_finite_prime_truncation_p_50ceef9078 (P : ℕ) (hP : 2 ≤ P) (c : ℕ → ℝ) : 0 ≤ ∑ p ∈ (Finset.range (P+1)).filter Nat.Prime, (c p)^2 * Real.log (p:ℝ) / (p:ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
