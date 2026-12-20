import Mathlib

theorem t1a : (∑ d ∈ (12:ℕ).divisors, d : ℕ) = 28 := by decide

theorem t1b : (∑ k ∈ Finset.Icc (1:ℕ) 12, (1:ℝ)/(k:ℝ)) = 86021/27720 := by
  simp [Finset.sum_Icc_succ_top]
  norm_num
