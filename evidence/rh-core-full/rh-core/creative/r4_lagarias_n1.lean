import Mathlib
theorem r4_lagarias_n1 : (∑ d ∈ Nat.divisors 1, (d:ℝ)) ≤ (1:ℝ) + Real.exp 1 * Real.log 1 := by
  simp
#print axioms r4_lagarias_n1
