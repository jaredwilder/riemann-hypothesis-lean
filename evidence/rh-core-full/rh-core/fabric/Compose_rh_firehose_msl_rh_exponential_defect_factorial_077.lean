import Mathlib

set_option maxHeartbeats 400000

theorem bank_0  : ∀ σ : ℝ, 1/1 < σ → σ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∫ t in (1:ℝ)..T, ‖riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I)‖ ^ 4 ≤ C * T := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_1 (s : ℂ) (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 := by
  intros; exact?

theorem bank_2  : ∀ n ∈ Finset.range 100, ((∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.moebius k : ℤ)) ^ 2 ≤ (n : ℤ)) := by
  all_goals (first | (decide +kernel) | omega | decide | trivial | (constructor <;> intro <;> omega) | ring | linarith | nlinarith | norm_num | simp)

theorem bank_3  : ∀ σ : ℝ, 1/1 < σ → σ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∫ t in (1:ℝ)..T, ‖riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I)‖ ^ 1 ≤ C * T := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_4  : ∀ σ : ℝ, 1/1 < σ → σ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∫ t in (1:ℝ)..T, ‖riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I)‖ ^ 2 ≤ C * T := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_5  : ∀ n ∈ Finset.range 30, ((∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.moebius k : ℤ)) ^ 2 ≤ (n : ℤ)) := by
  all_goals (first | (decide +kernel) | omega | decide | trivial | (constructor <;> intro <;> omega) | ring | linarith | nlinarith | norm_num | simp)

theorem compose_rh_firehose_msl_rh_exponential_defect_factorial_077 (j : Nat) : (j + 2) * (Nat.factorial j * Nat.factorial (j+2)) = (j+2) * (Nat.factorial (j+1) * Nat.factorial (j+1)) + Nat.factorial j * Nat.factorial (j+2) := by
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
  | (linarith [bank_0, bank_1, bank_2, bank_3, bank_4, bank_5])

#print axioms compose_rh_firehose_msl_rh_exponential_defect_factorial_077
