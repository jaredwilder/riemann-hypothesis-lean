import Mathlib

set_option maxHeartbeats 400000

theorem bank_0 (p : ℕ) (hp : p.Prime) : ∑ d ∈ p.divisors, d = p + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_1  : ∑ d ∈ (1:ℕ).divisors, d = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_2  : ∑ d ∈ (2:ℕ).divisors, d = 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_3  : 0 < Real.exp Real.eulerMascheroniConstant := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_4 (n : ℕ) : ArithmeticFunction.sigma 1 n = ∑ d ∈ n.divisors, d := by
  intros; exact?

theorem bank_5 (x : ℝ) (hx : 1 ≤ x) : 0 ≤ Real.log x := by
  intros; exact?

theorem bank_6 (s : ℂ) (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 := by
  intros; exact?

theorem bank_7  : riemannZeta 1 ≠ 0 := by
  intros; exact?

theorem compose_robin_bound_direct_T  : ∀ n : ℕ, 5041 ≤ n → ((∑ d ∈ n.divisors, d : ℕ) : ℝ) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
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
  | (exact bank_3)
  | (simpa using bank_3)
  | (exact bank_3 _)
  | (exact bank_4)
  | (simpa using bank_4)
  | (exact bank_4 _)
  | (exact bank_5)
  | (simpa using bank_5)
  | (exact bank_5 _)
  | (exact bank_6)
  | (simpa using bank_6)
  | (exact bank_6 _)
  | (exact bank_7)
  | (simpa using bank_7)
  | (exact bank_7 _)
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
  | (exact bank_3 ‹_›)
  | (exact (bank_3).mp ‹_›)
  | (exact (bank_3).mpr ‹_›)
  | (exact bank_3 (by assumption))
  | (simpa using bank_3 ‹_›)
  | (exact bank_4 ‹_›)
  | (exact (bank_4).mp ‹_›)
  | (exact (bank_4).mpr ‹_›)
  | (exact bank_4 (by assumption))
  | (simpa using bank_4 ‹_›)
  | (exact bank_5 ‹_›)
  | (exact (bank_5).mp ‹_›)
  | (exact (bank_5).mpr ‹_›)
  | (exact bank_5 (by assumption))
  | (simpa using bank_5 ‹_›)
  | (exact bank_6 ‹_›)
  | (exact (bank_6).mp ‹_›)
  | (exact (bank_6).mpr ‹_›)
  | (exact bank_6 (by assumption))
  | (simpa using bank_6 ‹_›)
  | (exact bank_7 ‹_›)
  | (exact (bank_7).mp ‹_›)
  | (exact (bank_7).mpr ‹_›)
  | (exact bank_7 (by assumption))
  | (simpa using bank_7 ‹_›)
  | (linarith [bank_0, bank_1, bank_2, bank_3, bank_4, bank_5, bank_6, bank_7])

#print axioms compose_robin_bound_direct_T
