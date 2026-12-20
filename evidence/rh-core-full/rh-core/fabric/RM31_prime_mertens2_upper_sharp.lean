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


theorem RM29_int (b c : ℝ) (hb : 2 ≤ b) :
    ∫ t in Set.Ioc (2:ℝ) b, t⁻¹ / Real.log t ^ 2 * (Real.log t + c)
      = (Real.log (Real.log b) - Real.log (Real.log 2)) - c * ((Real.log b)⁻¹ - (Real.log 2)⁻¹) := by
  have hd : ∀ x ∈ Set.uIcc (2:ℝ) b, HasDerivAt
      (fun x : ℝ => Real.log (Real.log x) - c * (Real.log x)⁻¹)
      (x⁻¹ / Real.log x ^ 2 * (Real.log x + c)) x := by
    intro x hx
    rw [Set.uIcc_of_le hb] at hx
    have hx1 : 1 < x := by linarith [hx.1]
    have hL : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    have hx0 : x ≠ 0 := by linarith
    have hA1 := (Real.hasDerivAt_log hx0).log hL
    have hA2 := ((Real.hasDerivAt_log hx0).inv hL).const_mul c
    exact (hA1.sub hA2).congr_deriv (by field_simp <;> ring)
  have hc : ContinuousOn (fun x : ℝ => x⁻¹ / Real.log x ^ 2 * (Real.log x + c)) (Set.Icc (2:ℝ) b) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.div
      · exact continuousOn_id.inv₀ (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')
      · exact (Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')).pow 2
      · intro t ht; exact pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
    · exact (Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')).add
        continuousOn_const
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹ / Real.log x ^ 2 * (Real.log x + c))
      MeasureTheory.volume 2 b := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hb]; exact hc
  rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

theorem RM29_intOn (b c : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t ^ 2 * (Real.log t + c)) (Set.Ioc (2:ℝ) b) := by
  have hc : ContinuousOn (fun x : ℝ => x⁻¹ / Real.log x ^ 2 * (Real.log x + c)) (Set.Icc (2:ℝ) b) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.div
      · exact continuousOn_id.inv₀ (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')
      · exact (Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')).pow 2
      · intro t ht; exact pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
    · exact (Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')).add
        continuousOn_const
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

-- Mertens' second theorem, SHARP (coefficient 1), von Mangoldt form:
-- sum_{2<n<=b} Lambda(n)/(n log n) = log log b + O(1), explicit constants both sides.
theorem RM29_mertens_second_sharp (b : ℝ) (hb : 2 ≤ b) :
    Real.log (Real.log b) - Real.log (Real.log 2) + 1
        - (2 * (Real.log 2 + 1) + Real.log 2 + (Real.log 4 + 4)) * (Real.log 2)⁻¹ ≤
      ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => (Real.log t)⁻¹) k * RM28w k ∧
    ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => (Real.log t)⁻¹) k * RM28w k ≤
      Real.log (Real.log b) - Real.log (Real.log 2) + 1 + (2 * (Real.log 4 + 4) + 1) * (Real.log 2)⁻¹ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hderiv : ∀ t : ℝ, 1 < t →
      HasDerivAt (fun t : ℝ => (Real.log t)⁻¹) (-(t⁻¹) / (Real.log t) ^ 2) t := by
    intro t ht
    exact (Real.hasDerivAt_log (by linarith : (0:ℝ) < t).ne').inv (Real.log_pos ht).ne'
  have hdiff : ∀ t ∈ Set.Icc (2:ℝ) b, DifferentiableAt ℝ (fun t : ℝ => (Real.log t)⁻¹) t :=
    fun t ht => (hderiv t (by linarith [ht.1])).differentiableAt
  have hint : MeasureTheory.IntegrableOn (deriv (fun t : ℝ => (Real.log t)⁻¹)) (Set.Icc (2:ℝ) b) := by
    have heq : Set.EqOn (deriv (fun t : ℝ => (Real.log t)⁻¹)) (fun t => -(t⁻¹) / (Real.log t) ^ 2)
        (Set.Icc (2:ℝ) b) := fun t ht => (hderiv t (by linarith [ht.1])).deriv
    have hc : ContinuousOn (fun t : ℝ => -(t⁻¹) / (Real.log t) ^ 2) (Set.Icc (2:ℝ) b) := by
      apply ContinuousOn.div
      · exact (continuousOn_id.inv₀ (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')).neg
      · exact (Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')).pow 2
      · intro t ht; exact pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
    exact (hc.congr heq).integrableOn_Icc
  have hA := sum_mul_eq_sub_sub_integral_mul RM28w (by norm_num : (0:ℝ) ≤ 2) hb hdiff hint
  rw [hA]
  beta_reduce
  have hfI : MeasureTheory.IntegrableOn
      (fun t => deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM28w k)
      (Set.Ioc (2:ℝ) b) :=
    (integrableOn_mul_sum_Icc RM28w (by norm_num) hint).mono_set Set.Ioc_subset_Icc_self
  have hpt : ∀ t ∈ Set.Ioc (2:ℝ) b,
      (-fun t => deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM28w k) t
        = t⁻¹ / Real.log t ^ 2 * ∑ k ∈ Icc 0 ⌊t⌋₊, RM28w k := by
    intro t ht
    simp only [Pi.neg_apply]
    rw [(hderiv t (by linarith [ht.1])).deriv]
    ring
  have hup : ∫ t in Set.Ioc (2:ℝ) b,
      -(deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM28w k)
      ≤ ∫ t in Set.Ioc (2:ℝ) b, t⁻¹ / Real.log t ^ 2 * (Real.log t + (Real.log 4 + 4)) := by
    apply MeasureTheory.setIntegral_mono_on hfI.neg (RM29_intOn b _) measurableSet_Ioc
    intro t ht
    rw [hpt t ht]
    have ht0 : 0 < t := by linarith [ht.1]
    exact mul_le_mul_of_nonneg_left (RM28_R_bounds t (by linarith [ht.1])).2 (by positivity)
  have hlo : ∫ t in Set.Ioc (2:ℝ) b, t⁻¹ / Real.log t ^ 2 * (Real.log t + -(Real.log 2 + 1))
      ≤ ∫ t in Set.Ioc (2:ℝ) b,
      -(deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM28w k) := by
    apply MeasureTheory.setIntegral_mono_on (RM29_intOn b _) hfI.neg measurableSet_Ioc
    intro t ht
    rw [hpt t ht]
    have ht0 : 0 < t := by linarith [ht.1]
    have := (RM28_R_bounds t (by linarith [ht.1])).1
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [MeasureTheory.integral_neg, RM29_int b _ hb] at hup hlo
  have hRb := RM28_R_bounds b (by linarith)
  have hR2 := RM28_R_bounds 2 (by norm_num)
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have hLb : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) hb
  have hinvb : (Real.log b)⁻¹ ≤ (Real.log 2)⁻¹ := inv_anti₀ hl2 hLb
  have hinvb0 : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr hlb.le
  have hinv20 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hl2.le
  have eb : (Real.log b)⁻¹ * Real.log b = 1 := inv_mul_cancel₀ hlb.ne'
  have e2 : (Real.log 2)⁻¹ * Real.log 2 = 1 := inv_mul_cancel₀ hl2.ne'
  have pb1 := mul_le_mul_of_nonneg_left hRb.1 hinvb0
  have pb2 := mul_le_mul_of_nonneg_left hRb.2 hinvb0
  have p21 := mul_le_mul_of_nonneg_left hR2.1 hinv20
  have p22 := mul_le_mul_of_nonneg_left hR2.2 hinv20
  have qK := mul_le_mul_of_nonneg_left hinvb (by linarith : (0:ℝ) ≤ Real.log 4 + 4)
  have qc := mul_le_mul_of_nonneg_left hinvb (by linarith : (0:ℝ) ≤ Real.log 2 + 1)
  have qK0 := mul_nonneg (by linarith : (0:ℝ) ≤ Real.log 4 + 4) hinvb0
  have qc0 := mul_nonneg (by linarith : (0:ℝ) ≤ Real.log 2 + 1) hinvb0
  constructor <;> nlinarith


noncomputable def RM19c (k : ℕ) : ℝ := (fun t : ℝ => 1 / t) k * (if k.Prime then Real.log k else 0)

-- Mertens 2 for PRIMES, sharp upper: sum_{2<p<=b} 1/p <= log log b - log log 2 + 1 + (2K+1)/log 2.
theorem RM31_prime_mertens2_upper_sharp (b : ℝ) (hb : 2 ≤ b) :
    ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => (Real.log t)⁻¹) k * RM19c k ≤
      Real.log (Real.log b) - Real.log (Real.log 2) + 1 + (2 * (Real.log 4 + 4) + 1) * (Real.log 2)⁻¹ := by
  refine le_trans ?_ (RM29_mertens_second_sharp b hb).2
  apply sum_le_sum
  intro k hk
  simp only [mem_Ioc, Nat.floor_ofNat] at hk
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hl : 0 ≤ (Real.log k)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by linarith))
  apply mul_le_mul_of_nonneg_left _ hl
  unfold RM19c RM28w
  by_cases hp : k.Prime
  · rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp]; simp only [one_div]; ring_nf; rfl
  · rw [if_neg hp, mul_zero]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

#print axioms RM31_prime_mertens2_upper_sharp
