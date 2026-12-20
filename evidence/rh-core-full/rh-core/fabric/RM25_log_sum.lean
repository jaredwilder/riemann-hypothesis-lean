import Mathlib

open Finset

-- sum_{n<=N} log n is between N log N - N and N log N.
theorem RM25_log_sum_bounds (N : ℕ) :
    (N:ℝ) * Real.log N - N ≤ ∑ n ∈ Ioc 0 N, Real.log n ∧
    ∑ n ∈ Ioc 0 N, Real.log n ≤ (N:ℝ) * Real.log N := by
  constructor
  · induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]
      push_cast
      have key : ((n:ℝ) + 1) * Real.log ((n:ℝ) + 1) ≤ n * Real.log n + Real.log ((n:ℝ) + 1) + 1 := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp
        · have hn : (0:ℝ) < n := by exact_mod_cast h
          have hq := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ) + 1) / n by positivity)
          rw [Real.log_div (by positivity) hn.ne'] at hq
          have e : ((n:ℝ) + 1) / n - 1 = 1 / n := by field_simp <;> ring
          rw [e] at hq
          have hm : (n:ℝ) * (Real.log ((n:ℝ) + 1) - Real.log n) ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hq hn.le
            rwa [mul_one_div_cancel hn.ne'] at this
          nlinarith
      linarith
  · have h : ∀ n ∈ Ioc 0 N, Real.log n ≤ Real.log N := by
      intro n hn
      rw [mem_Ioc] at hn
      exact Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)
    have := Finset.sum_le_card_nsmul (Ioc 0 N) (fun n : ℕ => Real.log n) (Real.log N) h
    rw [Nat.card_Ioc, nsmul_eq_mul] at this
    simpa using this

#print axioms RM25_log_sum_bounds
