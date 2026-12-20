import Mathlib

open Finset Filter Asymptotics Topology MeasureTheory Set

theorem RM51h_integrable (f : ℕ → ℝ) (r s : ℝ) (hr : 0 ≤ r) (hrs : r < s)
    (hO : (fun t : ℝ => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) =O[Filter.atTop] fun t => t ^ r) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * t ^ (-s - 1)) (Set.Ici 1) := by
  have hg : LocallyIntegrableOn (fun t : ℝ => t ^ (-s - 1)) (Set.Ici 1) := by
    refine ContinuousOn.locallyIntegrableOn (fun t ht => ?_) measurableSet_Ici
    exact (Real.continuousAt_rpow_const _ _ <|
      Or.inl (zero_lt_one.trans_le ht).ne').continuousWithinAt
  have h₁ : LocallyIntegrableOn
      (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * t ^ (-s - 1)) (Set.Ici 1) := by
    have h := locallyIntegrableOn_mul_sum_Icc f (m := 1) (zero_le_one : (0 : ℝ) ≤ 1) hg
    convert h using 1
    funext t
    ring
  refine h₁.integrableOn_of_isBigO_atTop (g := fun t : ℝ => t ^ (r + (-s - 1))) ?_ ?_
  · exact IsBigO.mul_atTop_rpow_of_isBigO_rpow r (-s - 1) (r + (-s - 1)) hO
      (isBigO_refl _ _) le_rfl
  · exact integrableAtFilter_rpow_atTop_iff.mpr (by linarith)

#print axioms RM51h_integrable
