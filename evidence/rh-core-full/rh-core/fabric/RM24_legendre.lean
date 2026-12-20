import Mathlib

open Finset

-- Legendre / Chebyshev identity: sum_{n<=N} log n = sum_{d<=N} Lambda(d) floor(N/d).
theorem RM24_legendre (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Real.log n =
      ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∀ n ∈ Ioc 0 N, Real.log n =
      ∑ d ∈ Ioc 0 N, (if d ∣ n then ArithmeticFunction.vonMangoldt d else 0) := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn.1, (Nat.le_of_dvd hn.1 hd).trans hn.2⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [sum_congr rfl h1, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]

#print axioms RM24_legendre
