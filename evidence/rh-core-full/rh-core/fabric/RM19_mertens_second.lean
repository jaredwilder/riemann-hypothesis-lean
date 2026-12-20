import Mathlib

open Finset

-- Mertens bridge, step 1: Abel summation with the theta weights c k = log k on primes, f(t) = 1/t, from 2 to b.
theorem RM17_mertens_abel (b : ℝ) (hb : 2 ≤ b) :
    ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => 1 / t) k * (if k.Prime then Real.log k else 0) =
      (1 / b) * (∑ k ∈ Icc 0 ⌊b⌋₊, (if k.Prime then Real.log k else 0)) -
      (1 / 2) * (∑ k ∈ Icc 0 ⌊(2:ℝ)⌋₊, (if k.Prime then Real.log k else 0)) -
      ∫ t in Set.Ioc (2:ℝ) b, deriv (fun t : ℝ => 1 / t) t *
        ∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then Real.log k else 0) := by
  have hdiff : ∀ t ∈ Set.Icc (2:ℝ) b, DifferentiableAt ℝ (fun t : ℝ => 1 / t) t := by
    intro t ht
    have : t ≠ 0 := by linarith [ht.1]
    exact (differentiableAt_const _).div differentiableAt_id this
  have hint : MeasureTheory.IntegrableOn (deriv (fun t : ℝ => 1 / t)) (Set.Icc (2:ℝ) b) := by
    have hcont : ContinuousOn (deriv (fun t : ℝ => 1 / t)) (Set.Icc (2:ℝ) b) := by
      have heq : Set.EqOn (deriv (fun t : ℝ => 1 / t)) (fun t => -(t ^ 2)⁻¹) (Set.Icc (2:ℝ) b) := by
        intro t ht
        have : t ≠ 0 := by linarith [ht.1]
        simp only [one_div]
        rw [deriv_inv]
      refine ContinuousOn.congr ?_ heq
      apply ContinuousOn.neg
      apply ContinuousOn.inv₀ (continuousOn_pow 2)
      intro t ht
      have : t ≠ 0 := by linarith [ht.1]
      positivity
    exact hcont.integrableOn_Icc
  exact sum_mul_eq_sub_sub_integral_mul (fun k : ℕ => if k.Prime then Real.log k else 0)
    (by norm_num) hb hdiff hint


-- Mertens' first theorem, upper half, whole: sum over primes 2 < p <= b of (log p)/p <= K (1 + log(b/2)), K = log 4 + 4.
theorem RM17c_mertens_first_upper (b : ℝ) (hb : 2 ≤ b) :
    ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => 1 / t) k * (if k.Prime then Real.log k else 0)
      ≤ (Real.log 4 + 4) * (1 + Real.log (b / 2)) := by
  set K : ℝ := Real.log 4 + 4 with hK
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hS : ∀ t : ℝ, (∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then Real.log k else 0)) = Chebyshev.theta t := by
    intro t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hθ : ∀ t : ℝ, 0 ≤ t → Chebyshev.theta t ≤ K * t := fun t ht =>
    (Chebyshev.theta_le_psi t).trans (Chebyshev.psi_le_const_mul_self ht)
  rw [RM17_mertens_abel b hb, hS b, hS 2]
  have hb0 : 0 < b := by linarith
  have h1 : (1 / b) * Chebyshev.theta b ≤ K := by
    have := hθ b hb0.le
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb0]
    linarith
  have h2 : 0 ≤ (1 / 2) * Chebyshev.theta 2 := by
    have := Chebyshev.theta_nonneg 2
    positivity
  have hderiv : ∀ t : ℝ, t ≠ 0 → deriv (fun t : ℝ => 1 / t) t = -(t ^ 2)⁻¹ := by
    intro t ht
    simp only [one_div]
    rw [deriv_inv]
  have hint : MeasureTheory.IntegrableOn (deriv (fun t : ℝ => 1 / t)) (Set.Icc (2:ℝ) b) := by
    have hcont : ContinuousOn (deriv (fun t : ℝ => 1 / t)) (Set.Icc (2:ℝ) b) := by
      have heq : Set.EqOn (deriv (fun t : ℝ => 1 / t)) (fun t => -(t ^ 2)⁻¹) (Set.Icc (2:ℝ) b) := by
        intro t ht
        exact hderiv t (by linarith [ht.1])
      refine ContinuousOn.congr ?_ heq
      apply ContinuousOn.neg
      apply ContinuousOn.inv₀ (continuousOn_pow 2)
      intro t ht
      have : t ≠ 0 := by linarith [ht.1]
      positivity
    exact hcont.integrableOn_Icc
  have hgI : MeasureTheory.IntegrableOn
      (fun t => deriv (fun t : ℝ => 1 / t) t * ∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then Real.log k else 0))
      (Set.Ioc (2:ℝ) b) :=
    (integrableOn_mul_sum_Icc (fun k : ℕ => if k.Prime then Real.log k else 0) (by norm_num) hint).mono_set
      Set.Ioc_subset_Icc_self
  have hKI : MeasureTheory.IntegrableOn (fun t : ℝ => K * t⁻¹) (Set.Ioc (2:ℝ) b) := by
    have hc : ContinuousOn (fun t : ℝ => K * t⁻¹) (Set.Icc (2:ℝ) b) := by
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro t ht
      have : t ≠ 0 := by linarith [ht.1]
      exact this
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmono : ∫ t in Set.Ioc (2:ℝ) b,
      -(deriv (fun t : ℝ => 1 / t) t * ∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then Real.log k else 0))
      ≤ ∫ t in Set.Ioc (2:ℝ) b, K * t⁻¹ := by
    apply MeasureTheory.setIntegral_mono_on hgI.neg hKI measurableSet_Ioc
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [Pi.neg_apply]
    rw [hderiv t ht0.ne', hS t]
    have hth := hθ t ht0.le
    have hpos : 0 < t ^ 2 := by positivity
    have : -(-(t ^ 2)⁻¹ * Chebyshev.theta t) = Chebyshev.theta t / t ^ 2 := by
      field_simp
    rw [this, div_le_iff₀ hpos]
    have : K * t⁻¹ * t ^ 2 = K * t := by field_simp
    rw [this]
    exact hth
  have hval : ∫ t in Set.Ioc (2:ℝ) b, K * t⁻¹ = K * Real.log (b / 2) := by
    rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul,
      integral_inv_of_pos (by norm_num) hb0]
  rw [MeasureTheory.integral_neg, hval] at hmono
  linarith [h1, h2, hmono]

-- Mertens' second theorem, upper half. Weights: c k = (1/k) * (log k on primes), the Mertens-1 summand.
noncomputable def RM19c (k : ℕ) : ℝ := (fun t : ℝ => 1 / t) k * (if k.Prime then Real.log k else 0)

theorem RM19_partial_le (t : ℝ) (ht : 2 ≤ t) :
    ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k ≤ Real.log 2 / 2 + (Real.log 4 + 4) * (1 + Real.log (t / 2)) := by
  have h2t : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have hsplit : Icc 0 ⌊t⌋₊ = Icc 0 2 ∪ Ioc 2 ⌊t⌋₊ := by
    ext n; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 0 2) (Ioc 2 ⌊t⌋₊) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  rw [hsplit, sum_union hdisj]
  have hI : (Icc 0 2 : Finset ℕ) = {0, 1, 2} := by decide
  have h02 : ∑ k ∈ Icc 0 2, RM19c k = Real.log 2 / 2 := by
    rw [hI]; simp [RM19c, Nat.prime_two]
    all_goals ring
  have hup := RM17c_mertens_first_upper t ht
  rw [Nat.floor_ofNat] at hup
  have hup' : ∑ k ∈ Ioc 2 ⌊t⌋₊, RM19c k ≤ (Real.log 4 + 4) * (1 + Real.log (t / 2)) := hup
  linarith

theorem RM19_partial_nonneg (t : ℝ) : 0 ≤ ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k := by
  apply sum_nonneg
  intro k _
  unfold RM19c
  split_ifs
  · exact mul_nonneg (by positivity) (Real.log_natCast_nonneg k)
  · simp

-- Mertens' second theorem, upper half, whole: sum over primes 2 < p <= b of 1/p (written (log p)^-1 * (log p)/p)
-- <= B + B (log log b - log log 2), B = (log 2/2 + K)/log 2 + K, K = log 4 + 4.
theorem RM19_mertens_second_upper (b : ℝ) (hb : 2 ≤ b) :
    ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => (Real.log t)⁻¹) k * RM19c k
      ≤ ((Real.log 2 / 2 + (Real.log 4 + 4)) / Real.log 2 + (Real.log 4 + 4)) *
        (1 + (Real.log (Real.log b) - Real.log (Real.log 2))) := by
  set K : ℝ := Real.log 4 + 4 with hK
  set B : ℝ := (Real.log 2 / 2 + K) / Real.log 2 + K with hB
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hSB : ∀ t : ℝ, 2 ≤ t → ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k ≤ B * Real.log t := by
    intro t ht
    have hp := RM19_partial_le t ht
    have hL : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
    have hlt : Real.log (t / 2) = Real.log t - Real.log 2 := Real.log_div (by linarith) (by norm_num)
    have hA : 0 ≤ Real.log 2 / 2 + K := by positivity
    have key : Real.log 2 / 2 + K ≤ (Real.log 2 / 2 + K) / Real.log 2 * Real.log t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      nlinarith
    rw [hlt] at hp
    rw [hB]
    nlinarith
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
  have hb0 : 0 < b := by linarith
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have h1 : (Real.log b)⁻¹ * ∑ k ∈ Icc 0 ⌊b⌋₊, RM19c k ≤ B := by
    rw [inv_mul_le_iff₀ hlb]
    have := hSB b hb
    linarith [mul_comm (Real.log b) B]
  have h2 : 0 ≤ (Real.log 2)⁻¹ * ∑ k ∈ Icc 0 ⌊(2:ℝ)⌋₊, RM19c k :=
    mul_nonneg (inv_nonneg.mpr hl2.le) (RM19_partial_nonneg 2)
  have hgI : MeasureTheory.IntegrableOn
      (fun t => deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k)
      (Set.Ioc (2:ℝ) b) :=
    (integrableOn_mul_sum_Icc RM19c (by norm_num) hint).mono_set Set.Ioc_subset_Icc_self
  have hcI : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Icc (2:ℝ) b) := by
    apply ContinuousOn.div
    · exact continuousOn_id.inv₀ (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')
    · exact Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')
    · intro t ht; exact (Real.log_pos (by linarith [ht.1])).ne'
  have hBI : MeasureTheory.IntegrableOn (fun t : ℝ => B * (t⁻¹ / Real.log t)) (Set.Ioc (2:ℝ) b) :=
    ((continuousOn_const.mul hcI).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hmono : ∫ t in Set.Ioc (2:ℝ) b,
      -(deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k)
      ≤ ∫ t in Set.Ioc (2:ℝ) b, B * (t⁻¹ / Real.log t) := by
    apply MeasureTheory.setIntegral_mono_on hgI.neg hBI measurableSet_Ioc
    intro t ht
    simp only [Pi.neg_apply]
    have ht1 : 1 < t := by linarith [ht.1]
    rw [(hderiv t ht1).deriv]
    have hL : 0 < Real.log t := Real.log_pos ht1
    have ht0 : 0 < t := by linarith
    have e1 : -(-(t⁻¹) / Real.log t ^ 2 * ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k)
        = t⁻¹ / Real.log t * ((∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k) / Real.log t) := by ring
    have e2 : B * (t⁻¹ / Real.log t) = t⁻¹ / Real.log t * B := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ hL]
    linarith [hSB t ht.1.le]
  have hval : ∫ t in Set.Ioc (2:ℝ) b, B * (t⁻¹ / Real.log t)
      = B * (Real.log (Real.log b) - Real.log (Real.log 2)) := by
    have hd2 : ∀ x ∈ Set.uIcc (2:ℝ) b,
        HasDerivAt (fun x : ℝ => Real.log (Real.log x)) (x⁻¹ / Real.log x) x := by
      intro x hx
      rw [Set.uIcc_of_le hb] at hx
      exact (Real.hasDerivAt_log (by linarith [hx.1] : (0:ℝ) < x).ne').log
        (Real.log_pos (by linarith [hx.1])).ne'
    have hi2 : IntervalIntegrable (fun x : ℝ => x⁻¹ / Real.log x) MeasureTheory.volume 2 b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hb]; exact hcI
    rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hi2]
  rw [MeasureTheory.integral_neg, hval] at hmono
  nlinarith [h1, h2, hmono]

#print axioms RM19_mertens_second_upper
