import Mathlib

theorem t2a : ∀ n ∈ Finset.Icc (1080:ℕ) 1200, (∑ d ∈ n.divisors, d) ≤ 3844 := by decide +kernel

theorem t2b : (5.43:ℚ) ≤ ∑ k ∈ Finset.Icc (1:ℕ) 120, (1:ℚ)/(k:ℚ) := by decide +kernel

theorem t2c : ((∑ k ∈ Finset.Icc (1:ℕ) 120, (1:ℚ)/(k:ℚ) : ℚ) : ℝ) = ∑ k ∈ Finset.Icc (1:ℕ) 120, (1:ℝ)/(k:ℝ) := by
  push_cast; rfl

#print axioms t2a
#print axioms t2b
#print axioms t2c
