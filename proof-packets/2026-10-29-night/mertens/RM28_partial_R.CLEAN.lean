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

-- Mertens' first theorem, SHARP form for von Mangoldt: log N - 1 <= sum_{d<=N} Lambda(d)/d <= log N + (log 4 + 4).
theorem RM26_mertens_first_sharp (N : ℕ) (hN1 : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d / d ∧
    ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d / d ≤ Real.log N + (Real.log 4 + 4) := by
  have hN : (0:ℝ) < N := by exact_mod_cast hN1
  have hLeg := RM24_legendre N
  obtain ⟨lo, up⟩ := RM25_log_sum_bounds N
  have hΛ : ∀ d : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt d := fun d => ArithmeticFunction.vonMangoldt_nonneg
  have hsplit : ∀ c : ℝ, ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N:ℝ) / d - c) =
      (N:ℝ) * (∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d / d) -
        c * ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d := by
    intro c
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl; intro d _; ring
  constructor
  · have hle : ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) ≤
        ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N:ℝ) / d - 0) := by
      apply sum_le_sum; intro d _
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le (hΛ d)
    rw [hsplit, zero_mul, sub_zero] at hle
    have h3 : (N:ℝ) * (Real.log N - 1) ≤ (N:ℝ) * ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d / d := by
      nlinarith
    exact le_of_mul_le_mul_left h3 hN
  · have hge : ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N:ℝ) / d - 1) ≤
        ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
      apply sum_le_sum; intro d hd
      rw [mem_Ioc] at hd
      apply mul_le_mul_of_nonneg_left _ (hΛ d)
      have hd' : (0:ℝ) < d := by exact_mod_cast hd.1
      have h := Nat.lt_div_mul_add (a := N) hd.1
      have h' : (N:ℝ) < ((N / d : ℕ) : ℝ) * d + d := by exact_mod_cast h
      rw [div_sub_one hd'.ne', div_le_iff₀ hd']
      linarith
    rw [hsplit, one_mul] at hge
    have hpsi : ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d ≤ (Real.log 4 + 4) * N := by
      have h1 := Chebyshev.psi_le_const_mul_self (x := (N:ℝ)) hN.le
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Finset.Icc_eq_cons_Ioc (Nat.zero_le N),
        Finset.sum_cons] at h1
      simpa using h1
    have h3 : (N:ℝ) * ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d / d ≤
        (N:ℝ) * (Real.log N + (Real.log 4 + 4)) := by nlinarith
    exact le_of_mul_le_mul_left h3 hN


noncomputable def RM28w (k : ℕ) : ℝ := ArithmeticFunction.vonMangoldt k / k

-- R(t) = sum_{k<=t} Lambda(k)/k = log t + O(1), both sides, for t >= 1.
theorem RM28_R_bounds (t : ℝ) (ht : 1 ≤ t) :
    Real.log t - (Real.log 2 + 1) ≤ ∑ k ∈ Icc 0 ⌊t⌋₊, RM28w k ∧
    ∑ k ∈ Icc 0 ⌊t⌋₊, RM28w k ≤ Real.log t + (Real.log 4 + 4) := by
  have hN1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have hsum : ∑ k ∈ Icc 0 ⌊t⌋₊, RM28w k = ∑ d ∈ Ioc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt d / d := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons]
    simp [RM28w]
  obtain ⟨lo, up⟩ := RM26_mertens_first_sharp ⌊t⌋₊ hN1
  have hN0 : (0:ℝ) < ⌊t⌋₊ := by exact_mod_cast hN1
  have hN1' : (1:ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hN1
  have hNt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have ht2 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have h1 : Real.log ⌊t⌋₊ ≤ Real.log t := Real.log_le_log hN0 hNt
  have h2 : Real.log t ≤ Real.log 2 + Real.log ⌊t⌋₊ := by
    rw [← Real.log_mul (by norm_num) hN0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  rw [hsum]
  constructor <;> linarith

#print axioms RM28_R_bounds
