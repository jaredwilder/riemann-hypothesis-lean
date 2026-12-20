import Mathlib

open Finset

-- RM57a: EXACT Abel/Stieltjes identity for sum_{2<p<=b} 1/p with theta weights and f(t) = 1/(t log t):
-- sum 1/p = theta(b)/(b log b) - theta(2)/(2 log 2) + int_2^b theta(t) (log t + 1)/(t log t)^2 dt.
theorem RMA_prime_recip_abel (b : ℝ) (hb : 2 ≤ b) :
    ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => (t * Real.log t)⁻¹) k * (if k.Prime then Real.log k else 0) =
      (b * Real.log b)⁻¹ * (∑ k ∈ Icc 0 ⌊b⌋₊, (if k.Prime then Real.log k else 0)) -
      (2 * Real.log 2)⁻¹ * (∑ k ∈ Icc 0 ⌊(2:ℝ)⌋₊, (if k.Prime then Real.log k else 0)) -
      ∫ t in Set.Ioc (2:ℝ) b, deriv (fun t : ℝ => (t * Real.log t)⁻¹) t *
        ∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then Real.log k else 0) := by
  have hderiv : ∀ t : ℝ, 1 < t → HasDerivAt (fun t : ℝ => (t * Real.log t)⁻¹)
      (-(1 * Real.log t + t * t⁻¹) / (t * Real.log t) ^ 2) t := by
    intro t ht
    have h0 : (0:ℝ) < t := by linarith
    have hne : t * Real.log t ≠ 0 := (mul_pos h0 (Real.log_pos ht)).ne'
    exact ((hasDerivAt_id t).mul (Real.hasDerivAt_log h0.ne')).inv hne
  have hdiff : ∀ t ∈ Set.Icc (2:ℝ) b, DifferentiableAt ℝ (fun t : ℝ => (t * Real.log t)⁻¹) t :=
    fun t ht => (hderiv t (by linarith [ht.1])).differentiableAt
  have hint : MeasureTheory.IntegrableOn (deriv (fun t : ℝ => (t * Real.log t)⁻¹)) (Set.Icc (2:ℝ) b) := by
    have heq : Set.EqOn (deriv (fun t : ℝ => (t * Real.log t)⁻¹))
        (fun t => -(1 * Real.log t + t * t⁻¹) / (t * Real.log t) ^ 2) (Set.Icc (2:ℝ) b) :=
      fun t ht => (hderiv t (by linarith [ht.1])).deriv
    have hlog : ContinuousOn Real.log (Set.Icc (2:ℝ) b) :=
      Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')
    have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc (2:ℝ) b) :=
      continuousOn_id.inv₀ (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')
    have hc : ContinuousOn (fun t => -(1 * Real.log t + t * t⁻¹) / (t * Real.log t) ^ 2) (Set.Icc (2:ℝ) b) := by
      apply ContinuousOn.div
      · exact ((continuousOn_const.mul hlog).add (continuousOn_id.mul hinv)).neg
      · exact (continuousOn_id.mul hlog).pow 2
      · intro t ht
        have h0 : (0:ℝ) < t := by linarith [ht.1]
        exact pow_ne_zero 2 (mul_pos h0 (Real.log_pos (by linarith [ht.1]))).ne'
    exact (hc.congr heq).integrableOn_Icc
  exact sum_mul_eq_sub_sub_integral_mul (fun k : ℕ => if k.Prime then Real.log k else 0)
    (by norm_num) hb hdiff hint

#print axioms RMA_prime_recip_abel
