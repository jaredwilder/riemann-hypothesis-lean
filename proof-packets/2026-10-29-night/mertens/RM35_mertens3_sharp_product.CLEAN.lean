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


noncomputable def RM30d (k : ℕ) : ℝ := ArithmeticFunction.vonMangoldt k - (if k.Prime then Real.log k else 0)

theorem RM30_D_eq (t : ℝ) : ∑ k ∈ Icc 0 ⌊t⌋₊, RM30d k = Chebyshev.psi t - Chebyshev.theta t := by
  unfold RM30d
  rw [sum_sub_distrib, Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]

theorem RM30_D_le (t : ℝ) (ht : 1 ≤ t) : Chebyshev.psi t - Chebyshev.theta t ≤ 8 * t ^ ((3:ℝ)/4) := by
  have ht0 : 0 < t := by linarith
  have h0 := Chebyshev.psi_sub_theta_le ht
  have h := Real.log_le_rpow_div (x := t) ht0.le (by norm_num : (0:ℝ) < 1/4)
  have hs : Real.sqrt t = t ^ ((1:ℝ)/2) := Real.sqrt_eq_rpow t
  have hadd : t ^ ((1:ℝ)/2) * t ^ ((1:ℝ)/4) = t ^ ((3:ℝ)/4) := by
    rw [← Real.rpow_add ht0]; norm_num
  have hsq : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hdiv : t ^ ((1:ℝ)/4) / (1/4) = 4 * t ^ ((1:ℝ)/4) := by ring
  rw [hdiv] at h
  have hm : Real.sqrt t * Real.log t ≤ Real.sqrt t * (4 * t ^ ((1:ℝ)/4)) := mul_le_mul_of_nonneg_left h hsq
  rw [hs] at hm h0
  have e : t ^ ((1:ℝ)/2) * (4 * t ^ ((1:ℝ)/4)) = 4 * t ^ ((3:ℝ)/4) := by rw [← hadd]; ring
  nlinarith [hm, e]

-- The prime-power tail: sum_{1<n<=b} (Lambda(n) - [n prime] log n)/n <= 40 for all b >= 1.
theorem RM30_prime_power_tail (b : ℝ) (hb : 1 ≤ b) :
    ∑ k ∈ Ioc ⌊(1:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => 1 / t) k * RM30d k ≤ 40 := by
  have hb0 : 0 < b := by linarith
  have hderiv : ∀ t : ℝ, deriv (fun t : ℝ => 1 / t) t = -(t ^ 2)⁻¹ := by
    intro t; simp only [one_div]; rw [deriv_inv]
  have hdiff : ∀ t ∈ Set.Icc (1:ℝ) b, DifferentiableAt ℝ (fun t : ℝ => 1 / t) t := by
    intro t ht
    have : t ≠ 0 := by linarith [ht.1]
    exact (differentiableAt_const _).div differentiableAt_id this
  have hint : MeasureTheory.IntegrableOn (deriv (fun t : ℝ => 1 / t)) (Set.Icc (1:ℝ) b) := by
    have hcont : ContinuousOn (deriv (fun t : ℝ => 1 / t)) (Set.Icc (1:ℝ) b) := by
      have heq : Set.EqOn (deriv (fun t : ℝ => 1 / t)) (fun t => -(t ^ 2)⁻¹) (Set.Icc (1:ℝ) b) :=
        fun t _ => hderiv t
      refine ContinuousOn.congr ?_ heq
      apply ContinuousOn.neg
      apply ContinuousOn.inv₀ (continuousOn_pow 2)
      intro t ht
      have : t ≠ 0 := by linarith [ht.1]
      positivity
    exact hcont.integrableOn_Icc
  have hA := sum_mul_eq_sub_sub_integral_mul RM30d (by norm_num : (0:ℝ) ≤ 1) hb hdiff hint
  rw [hA]
  beta_reduce
  rw [RM30_D_eq b, RM30_D_eq 1]
  have hD1 : 0 ≤ Chebyshev.psi 1 - Chebyshev.theta 1 := by linarith [Chebyshev.theta_le_psi 1]
  have h1 : 1 / b * (Chebyshev.psi b - Chebyshev.theta b) ≤ 8 := by
    have hD := RM30_D_le b hb
    have hp : b ^ ((3:ℝ)/4) ≤ b := by
      have := Real.rpow_le_rpow_of_exponent_le hb (by norm_num : (3:ℝ)/4 ≤ 1)
      rwa [Real.rpow_one] at this
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb0]
    linarith
  have h2 : 0 ≤ 1 / 1 * (Chebyshev.psi 1 - Chebyshev.theta 1) := by linarith
  have hgI : MeasureTheory.IntegrableOn
      (fun t => deriv (fun t : ℝ => 1 / t) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM30d k) (Set.Ioc (1:ℝ) b) :=
    (integrableOn_mul_sum_Icc RM30d (by norm_num) hint).mono_set Set.Ioc_subset_Icc_self
  have hrc : ContinuousOn (fun t : ℝ => 8 * t ^ (-(5:ℝ)/4)) (Set.Icc (1:ℝ) b) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.rpow_const continuousOn_id
    intro t ht
    left
    have : t ≠ 0 := by linarith [ht.1]
    exact this
  have hrI : MeasureTheory.IntegrableOn (fun t : ℝ => 8 * t ^ (-(5:ℝ)/4)) (Set.Ioc (1:ℝ) b) :=
    hrc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmono : ∫ t in Set.Ioc (1:ℝ) b,
      -(deriv (fun t : ℝ => 1 / t) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM30d k)
      ≤ ∫ t in Set.Ioc (1:ℝ) b, 8 * t ^ (-(5:ℝ)/4) := by
    apply MeasureTheory.setIntegral_mono_on hgI.neg hrI measurableSet_Ioc
    intro t ht
    have ht1 : 1 ≤ t := ht.1.le
    have ht0 : 0 < t := by linarith
    simp only [Pi.neg_apply]
    rw [hderiv t, RM30_D_eq t]
    have hpos : 0 < t ^ 2 := by positivity
    have hneg : -(-(t ^ 2)⁻¹ * (Chebyshev.psi t - Chebyshev.theta t))
        = (Chebyshev.psi t - Chebyshev.theta t) / t ^ 2 := by field_simp
    rw [hneg, div_le_iff₀ hpos]
    have hr : t ^ (-(5:ℝ)/4) * t ^ 2 = t ^ ((3:ℝ)/4) := by
      rw [← Real.rpow_two, ← Real.rpow_add ht0]; norm_num
    have e : 8 * t ^ (-(5:ℝ)/4) * t ^ 2 = 8 * (t ^ (-(5:ℝ)/4) * t ^ 2) := by ring
    rw [e, hr]
    exact RM30_D_le t ht1
  have hval : ∫ t in Set.Ioc (1:ℝ) b, 8 * t ^ (-(5:ℝ)/4) ≤ 32 := by
    rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, Set.notMem_uIcc_of_lt (by norm_num) hb0⟩)]
    have he : (-(5:ℝ)/4) + 1 = -(1:ℝ)/4 := by norm_num
    rw [he, Real.one_rpow]
    have hA : 0 ≤ b ^ (-(1:ℝ)/4) := Real.rpow_nonneg hb0.le _
    have hcalc : (b ^ (-(1:ℝ)/4) - 1) / (-(1:ℝ)/4) = -4 * (b ^ (-(1:ℝ)/4) - 1) := by field_simp
    rw [hcalc]
    nlinarith
  rw [MeasureTheory.integral_neg] at hmono
  linarith [h1, h2, hmono, hval]


noncomputable def RM19c (k : ℕ) : ℝ := (fun t : ℝ => 1 / t) k * (if k.Prime then Real.log k else 0)

-- Mertens' first theorem for PRIMES, SHARP: log N - 41 <= sum_{p<=N} (log p)/p <= log N + log 4 + 4.
theorem RM32_prime_mertens1_sharp (N : ℕ) (hN1 : 1 ≤ N) :
    Real.log N - 41 ≤ ∑ k ∈ Ioc 0 N, RM19c k ∧ ∑ k ∈ Ioc 0 N, RM19c k ≤ Real.log N + (Real.log 4 + 4) := by
  obtain ⟨lo, up⟩ := RM26_mertens_first_sharp N hN1
  have hsplit : ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d / d =
      ∑ k ∈ Ioc 0 N, RM19c k + ∑ k ∈ Ioc 0 N, RM30d k / k := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro k _
    unfold RM19c RM30d; ring
  have htail : ∑ k ∈ Ioc 0 N, RM30d k / k ≤ 40 := by
    have h := RM30_prime_power_tail (N:ℝ) (by exact_mod_cast hN1)
    rw [Nat.floor_one, Nat.floor_natCast] at h
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le 1) hN1]
    have h0 : ∑ k ∈ Ioc 0 1, RM30d k / k = 0 := by simp [RM30d]
    rw [h0, zero_add]
    have e : ∑ k ∈ Ioc 1 N, RM30d k / k = ∑ k ∈ Ioc 1 N, (fun t : ℝ => 1 / t) k * RM30d k := by
      apply sum_congr rfl; intro k _; ring
    rw [e]; exact h
  have hle : ∑ k ∈ Ioc 0 N, RM19c k ≤ ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d / d := by
    apply sum_le_sum; intro k _
    unfold RM19c
    by_cases hp : k.Prime
    · rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp]; ring_nf; rfl
    · rw [if_neg hp, mul_zero]
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  constructor <;> linarith

theorem RM32_R_bounds (t : ℝ) (ht : 1 ≤ t) :
    Real.log t - (Real.log 2 + 41) ≤ ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k ∧
    ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k ≤ Real.log t + (Real.log 4 + 4) := by
  have hN1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have hsum : ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k = ∑ k ∈ Ioc 0 ⌊t⌋₊, RM19c k := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons]
    simp [RM19c]
  obtain ⟨lo, up⟩ := RM32_prime_mertens1_sharp ⌊t⌋₊ hN1
  have hN0 : (0:ℝ) < ⌊t⌋₊ := by exact_mod_cast hN1
  have hNt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have ht2 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have hN1' : (1:ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hN1
  have h1 : Real.log ⌊t⌋₊ ≤ Real.log t := Real.log_le_log hN0 hNt
  have h2 : Real.log t ≤ Real.log 2 + Real.log ⌊t⌋₊ := by
    rw [← Real.log_mul (by norm_num) hN0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  rw [hsum]
  constructor <;> linarith
-- Mertens' second theorem for PRIMES, SHARP (coefficient 1), both sides:
-- sum_{2<n<=b} 1/p over primes = log log b + O(1), explicit constants both sides.
theorem RM33_prime_mertens2_sharp (b : ℝ) (hb : 2 ≤ b) :
    Real.log (Real.log b) - Real.log (Real.log 2) + 1
        - (2 * (Real.log 2 + 41) + Real.log 2 + (Real.log 4 + 4)) * (Real.log 2)⁻¹ ≤
      ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => (Real.log t)⁻¹) k * RM19c k ∧
    ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => (Real.log t)⁻¹) k * RM19c k ≤
      Real.log (Real.log b) - Real.log (Real.log 2) + 1 + (2 * (Real.log 4 + 4) + 41) * (Real.log 2)⁻¹ := by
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
  have hA := sum_mul_eq_sub_sub_integral_mul RM19c (by norm_num : (0:ℝ) ≤ 2) hb hdiff hint
  rw [hA]
  beta_reduce
  have hfI : MeasureTheory.IntegrableOn
      (fun t => deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k)
      (Set.Ioc (2:ℝ) b) :=
    (integrableOn_mul_sum_Icc RM19c (by norm_num) hint).mono_set Set.Ioc_subset_Icc_self
  have hpt : ∀ t ∈ Set.Ioc (2:ℝ) b,
      (-fun t => deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k) t
        = t⁻¹ / Real.log t ^ 2 * ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k := by
    intro t ht
    simp only [Pi.neg_apply]
    rw [(hderiv t (by linarith [ht.1])).deriv]
    ring
  have hup : ∫ t in Set.Ioc (2:ℝ) b,
      -(deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k)
      ≤ ∫ t in Set.Ioc (2:ℝ) b, t⁻¹ / Real.log t ^ 2 * (Real.log t + (Real.log 4 + 4)) := by
    apply MeasureTheory.setIntegral_mono_on hfI.neg (RM29_intOn b _) measurableSet_Ioc
    intro t ht
    rw [hpt t ht]
    have ht0 : 0 < t := by linarith [ht.1]
    exact mul_le_mul_of_nonneg_left (RM32_R_bounds t (by linarith [ht.1])).2 (by positivity)
  have hlo : ∫ t in Set.Ioc (2:ℝ) b, t⁻¹ / Real.log t ^ 2 * (Real.log t + -(Real.log 2 + 41))
      ≤ ∫ t in Set.Ioc (2:ℝ) b,
      -(deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k) := by
    apply MeasureTheory.setIntegral_mono_on (RM29_intOn b _) hfI.neg measurableSet_Ioc
    intro t ht
    rw [hpt t ht]
    have ht0 : 0 < t := by linarith [ht.1]
    have := (RM32_R_bounds t (by linarith [ht.1])).1
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [MeasureTheory.integral_neg, RM29_int b _ hb] at hup hlo
  have hRb := RM32_R_bounds b (by linarith)
  have hR2 := RM32_R_bounds 2 (by norm_num)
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
  have qc := mul_le_mul_of_nonneg_left hinvb (by linarith : (0:ℝ) ≤ Real.log 2 + 41)
  have qK0 := mul_nonneg (by linarith : (0:ℝ) ≤ Real.log 4 + 4) hinvb0
  have qc0 := mul_nonneg (by linarith : (0:ℝ) ≤ Real.log 2 + 41) hinvb0
  constructor <;> nlinarith



theorem RM34_telescope (N : ℕ) (hN : 2 ≤ N) :
    ∑ k ∈ Ioc 2 N, 1 / ((k:ℝ) * ((k:ℝ) - 1)) = 1 / 2 - 1 / N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih]
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    have h1 : (n:ℝ) ≠ 0 := by linarith
    have h2 : (n:ℝ) + 1 ≠ 0 := by linarith
    have e : (n:ℝ) + 1 - 1 = n := by ring
    rw [e]
    field_simp
    ring

theorem RM34_term_upper (x : ℝ) (hx : 2 ≤ x) :
    Real.log (x / (x - 1)) ≤ 1 / x + 1 / (x * (x - 1)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx0 hx1)
  have e : x / (x - 1) - 1 = 1 / x + 1 / (x * (x - 1)) := by field_simp; ring
  linarith

theorem RM34_term_lower (x : ℝ) (hx : 2 ≤ x) : 1 / x ≤ Real.log (x / (x - 1)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx1 hx0)
  have hinv : Real.log (x / (x - 1)) = -Real.log ((x - 1) / x) := by
    rw [← Real.log_inv, inv_div]
  have e : (x - 1) / x - 1 = -(1 / x) := by field_simp; ring
  rw [hinv]; linarith

-- Mertens' third theorem, SHARP log form: sum_{2<p<=b} log(p/(p-1)) = log log b + O(1), both sides explicit.
theorem RM34_mertens3_sharp_log (b : ℝ) (hb : 2 ≤ b) :
    Real.log (Real.log b) - Real.log (Real.log 2) + 1
        - (2 * (Real.log 2 + 41) + Real.log 2 + (Real.log 4 + 4)) * (Real.log 2)⁻¹ ≤
      ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then Real.log ((k:ℝ) / ((k:ℝ) - 1)) else 0) ∧
    ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then Real.log ((k:ℝ) / ((k:ℝ) - 1)) else 0) ≤
      Real.log (Real.log b) - Real.log (Real.log 2) + 1 + (2 * (Real.log 4 + 4) + 41) * (Real.log 2)⁻¹
        + 1 / 2 := by
  obtain ⟨lo, up⟩ := RM33_prime_mertens2_sharp b hb
  have hN : 2 ≤ ⌊b⌋₊ := Nat.le_floor (by exact_mod_cast hb)
  have key : ∀ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (2:ℝ) ≤ k ∧
      (k.Prime → (fun t : ℝ => (Real.log t)⁻¹) k * RM19c k = 1 / (k:ℝ)) := by
    intro k hk
    simp only [mem_Ioc, Nat.floor_ofNat] at hk
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    refine ⟨hk2, fun hp => ?_⟩
    have hl : Real.log k ≠ 0 := (Real.log_pos (by linarith)).ne'
    unfold RM19c
    simp only [if_pos hp]
    field_simp
  constructor
  · refine le_trans lo (sum_le_sum ?_)
    intro k hk
    obtain ⟨h2, he⟩ := key k hk
    by_cases hp : k.Prime
    · rw [he hp, if_pos hp]; exact RM34_term_lower k h2
    · unfold RM19c; simp [hp]
  · have hle : ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then Real.log ((k:ℝ) / ((k:ℝ) - 1)) else 0) ≤
        ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, ((fun t : ℝ => (Real.log t)⁻¹) k * RM19c k
          + 1 / ((k:ℝ) * ((k:ℝ) - 1))) := by
      apply sum_le_sum
      intro k hk
      obtain ⟨h2, he⟩ := key k hk
      have hpos : 0 ≤ 1 / ((k:ℝ) * ((k:ℝ) - 1)) := by
        apply div_nonneg zero_le_one; apply mul_nonneg <;> linarith
      by_cases hp : k.Prime
      · rw [he hp, if_pos hp]; exact RM34_term_upper k h2
      · rw [if_neg hp]; unfold RM19c; simp [hp]
        exact mul_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith))
    rw [sum_add_distrib, Nat.floor_ofNat, RM34_telescope _ hN] at hle
    rw [Nat.floor_ofNat] at up
    have hNpos : 0 ≤ 1 / (⌊b⌋₊ : ℝ) := by positivity
    linarith

theorem RM35_log_prod (b : ℝ) :
    Real.log (∏ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then (k:ℝ) / ((k:ℝ) - 1) else 1)) =
      ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then Real.log ((k:ℝ) / ((k:ℝ) - 1)) else 0) := by
  rw [Real.log_prod]
  · apply sum_congr rfl; intro k _; split_ifs <;> simp
  · intro k hk
    simp only [mem_Ioc, Nat.floor_ofNat] at hk
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    split_ifs
    · exact (div_pos (by linarith) (by linarith)).ne'
    · norm_num

theorem RM35_prod_pos (b : ℝ) :
    0 < ∏ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then (k:ℝ) / ((k:ℝ) - 1) else 1) := by
  apply prod_pos
  intro k hk
  simp only [mem_Ioc, Nat.floor_ofNat] at hk
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  split_ifs
  · exact div_pos (by linarith) (by linarith)
  · norm_num

-- Mertens' third theorem, SHARP product form: prod_{2<p<=b} p/(p-1) is between c1 log b and c2 log b,
-- c1, c2 explicit positive constants (the true constant is e^gamma/2 ... here pinned up to the explicit band).
theorem RM35_mertens3_sharp_product (b : ℝ) (hb : 2 ≤ b) :
    Real.exp (-Real.log (Real.log 2) + 1
        - (2 * (Real.log 2 + 41) + Real.log 2 + (Real.log 4 + 4)) * (Real.log 2)⁻¹) * Real.log b ≤
      ∏ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then (k:ℝ) / ((k:ℝ) - 1) else 1) ∧
    ∏ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then (k:ℝ) / ((k:ℝ) - 1) else 1) ≤
      Real.exp (-Real.log (Real.log 2) + 1 + (2 * (Real.log 4 + 4) + 41) * (Real.log 2)⁻¹ + 1 / 2)
        * Real.log b := by
  obtain ⟨h1, h2⟩ := RM34_mertens3_sharp_log b hb
  rw [← RM35_log_prod] at h1 h2
  have hp := RM35_prod_pos b
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have hE : ∀ c : ℝ, Real.exp (Real.log (Real.log b) + c) = Real.exp c * Real.log b := by
    intro c; rw [Real.exp_add, Real.exp_log hlb, mul_comm]
  constructor
  · rw [← hE, ← Real.exp_log hp]
    apply Real.exp_le_exp.mpr; linarith
  · rw [← hE, ← Real.exp_log hp]
    apply Real.exp_le_exp.mpr; linarith

#print axioms RM35_mertens3_sharp_product
