import Mathlib

set_option maxHeartbeats 400000

theorem bank_0 (s : ℂ) (h1 : 1 ≤ s.re) : riemannZeta s ≠ 0 := by
  intros; exact riemannZeta_ne_zero_of_one_le_re ‹_›

theorem bank_1 (s : ℂ) (h0 : s.re ≤ 0) (hz : riemannZeta s = 0) : ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
  by_cases hint : ∃ n : ℕ, s = -(n : ℂ)
  · obtain ⟨n, rfl⟩ := hint
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨j, hj⟩
    · cases m with
      | zero => subst hm; norm_num [riemannZeta_zero] at hz
      | succ m => exact ⟨m, by rw [hm]; push_cast; ring⟩
    · exfalso
      have hpos : ∀ m : ℕ, ((n : ℂ) + 1) ≠ -(m : ℂ) := by
        intro m h
        have hre := congrArg Complex.re h
        simp at hre
        have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hs1 : ((n : ℂ) + 1) ≠ 1 := by
        intro h
        have h' : (n : ℂ) = 0 := by linear_combination h
        have h'' : n = 0 := by exact_mod_cast h'
        omega
      have hfe := riemannZeta_one_sub (s := (n : ℂ) + 1) hpos hs1
      have hleft : (1 - ((n : ℂ) + 1)) = -(n : ℂ) := by ring
      rw [hleft, hz] at hfe
      have hzeta : riemannZeta ((n : ℂ) + 1) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n])
      have hG : Complex.Gamma ((n : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero hpos
      have h2 : (2 : ℂ) * (2 * (π : ℂ)) ^ (-((n : ℂ) + 1)) ≠ 0 := by
        apply mul_ne_zero two_ne_zero
        simp [Real.pi_ne_zero]
      have hc : Complex.cos (π * ((n : ℂ) + 1) / 2) = 0 := by
        by_contra hc
        exact (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hG) hc) hzeta) hfe.symm
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h3 : (((n : ℂ) + 1) - (2 * (k : ℂ) + 1)) * π = 0 := by linear_combination 2 * hk
      have h4 : ((n : ℂ) + 1) - (2 * (k : ℂ) + 1) = 0 := (mul_eq_zero.mp h3).resolve_right hpi
      have h5 : ((n : ℤ) + 1) = 2 * k + 1 := by
        have : ((n : ℤ) : ℂ) + 1 = 2 * (k : ℂ) + 1 := by push_cast; linear_combination h4
        exact_mod_cast this
      omega
  · exfalso
    push_neg at hint
    have hfe := riemannZeta_one_sub (s := s) (fun n => hint n) (by intro h; subst h; norm_num at h0)
    exact riemannZeta_ne_zero_of_one_le_re (s := 1 - s) (by simp; linarith) (by rw [hfe, hz, mul_zero])

theorem bank_2 (t : ℝ) (ht : t ≠ 0) : riemannZeta (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_le_re
  simp

theorem bank_3 (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) : riemannZeta (1 - s) = 0 := by
  have hn : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h => by
    have hre := congrArg Complex.re h
    simp at hre
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hone : s ≠ 1 := fun h => by
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  rw [riemannZeta_one_sub hn hone, hz, mul_zero]

theorem bank_4 (s : ℂ) (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 := by
  intros; exact?

theorem bank_5 (s : ℂ) (h0 : 1 / 2 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) : ¬ (False) := by
  first | (decide +kernel) | norm_num | decide | simp | omega | (push_neg; norm_num)

theorem bank_6  : ∀ n ∈ Finset.range 30, ((∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.moebius k : ℤ)) ^ 2 ≤ (n : ℤ)) := by
  all_goals (first | (decide +kernel) | omega | decide | trivial | (constructor <;> intro <;> omega) | ring | linarith | nlinarith | norm_num | simp)

theorem compose_riemann_hypothesis_T  : RiemannHypothesis := by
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
  | (linarith [bank_0, bank_1, bank_2, bank_3, bank_4, bank_5, bank_6])

#print axioms compose_riemann_hypothesis_T
