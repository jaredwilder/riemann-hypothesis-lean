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

#print axioms RM17_mertens_abel
