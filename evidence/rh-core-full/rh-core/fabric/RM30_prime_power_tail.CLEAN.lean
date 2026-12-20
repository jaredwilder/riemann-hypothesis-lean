import Mathlib

open Finset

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

#print axioms RM30_prime_power_tail
