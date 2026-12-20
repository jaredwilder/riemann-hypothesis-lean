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
theorem RM17b_mertens_first_upper (b : ℝ) (hb : 2 ≤ b) :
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
  rw [hS] at hmono
  have : (∫ t in Set.Ioc (2:ℝ) b, deriv (fun t : ℝ => 1 / t) t * Chebyshev.theta t) =
      ∫ t in Set.Ioc (2:ℝ) b, deriv (fun t : ℝ => 1 / t) t * ∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then Real.log k else 0) := by
    congr 1; funext t; rw [hS t]
  nlinarith [h1, h2, hmono, this]

#print axioms RM17b_mertens_first_upper
