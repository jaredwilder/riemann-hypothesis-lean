import Mathlib

open scoped Real



set_option maxHeartbeats 0 in
theorem SeqAttack_robin_from_schoenfeld_T (hS : ∀ x : ℝ, 599 ≤ x → |(∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), Real.log p) - x| < Real.sqrt x * (Real.log x)^2 / (8 * Real.pi)) : ∀ n : ℕ, 5041 ≤ n → ((∑ d ∈ n.divisors, d : ℕ) : ℝ) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done) | (intros; exact?)

#print axioms SeqAttack_robin_from_schoenfeld_T
