import Mathlib

set_option maxHeartbeats 400000

theorem bank_0 (s : ℂ) (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 := by
  intros; exact?

theorem bank_1  : ∀ n ∈ Finset.range 100, ((∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.moebius k : ℤ)) ^ 2 ≤ (n : ℤ)) := by
  all_goals (first | (decide +kernel) | omega | decide | trivial | (constructor <;> intro <;> omega) | ring | linarith | nlinarith | norm_num | simp)

theorem bank_2  : ∀ n ∈ Finset.range 30, ((∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.moebius k : ℤ)) ^ 2 ≤ (n : ℤ)) := by
  all_goals (first | (decide +kernel) | omega | decide | trivial | (constructor <;> intro <;> omega) | ring | linarith | nlinarith | norm_num | simp)

theorem compose_rh_dvp_sharpen_c_T  : ∀ σ t : ℝ, 2 ≤ |t| → 1 - (1 / 1000) / Real.log |t| < σ → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  first
  | (exact bank_0)
  | (simpa using bank_0)
  | (exact bank_0 _)
  | (exact bank_1)
  | (simpa using bank_1)
  | (exact bank_1 _)
  | (exact bank_2)
  | (simpa using bank_2)
  | (exact bank_2 _)
  | (exact bank_0 ‹_›)
  | (exact (bank_0).mp ‹_›)
  | (exact (bank_0).mpr ‹_›)
  | (exact bank_0 (by assumption))
  | (simpa using bank_0 ‹_›)
  | (exact bank_1 ‹_›)
  | (exact (bank_1).mp ‹_›)
  | (exact (bank_1).mpr ‹_›)
  | (exact bank_1 (by assumption))
  | (simpa using bank_1 ‹_›)
  | (exact bank_2 ‹_›)
  | (exact (bank_2).mp ‹_›)
  | (exact (bank_2).mpr ‹_›)
  | (exact bank_2 (by assumption))
  | (simpa using bank_2 ‹_›)
  | (linarith [bank_0, bank_1, bank_2])

#print axioms compose_rh_dvp_sharpen_c_T
