import Mathlib

set_option autoImplicit false

/-- Finite horizontal hinge / stop-loss potential. -/
def epoch31TentPotential {I : Type*} (s : Finset I) (f : I → ℝ) (a : ℝ) : ℝ :=
  ∑ i ∈ s, max (f i - a) 0

private theorem hinge_second_difference_is_tent (x a h : ℝ) (hh : 0 ≤ h) :
    max (x - (a - h)) 0 - 2 * max (x - a) 0 + max (x - (a + h)) 0 =
      max (h - |x - a|) 0 := by
  by_cases h₁ : x ≤ a - h
  · have hxa : x - a ≤ 0 := by linarith
    have hxm : x - (a - h) ≤ 0 := by linarith
    have hxp : x - (a + h) ≤ 0 := by linarith
    have habs : |x - a| = a - x := by
      rw [abs_of_nonpos hxa]
      ring
    rw [max_eq_right hxm, max_eq_right hxa, max_eq_right hxp, habs]
    rw [max_eq_right (by linarith)]
    ring
  · have ham : a - h < x := lt_of_not_ge h₁
    by_cases h₂ : x ≤ a
    · have hxa : x - a ≤ 0 := by linarith
      have hxm : 0 ≤ x - (a - h) := by linarith
      have hxp : x - (a + h) ≤ 0 := by linarith
      have habs : |x - a| = a - x := by
        rw [abs_of_nonpos hxa]
        ring
      rw [max_eq_left hxm, max_eq_right hxa, max_eq_right hxp, habs]
      rw [max_eq_left (by linarith)]
      ring
    · have hax : a < x := lt_of_not_ge h₂
      have hxa : 0 ≤ x - a := by linarith
      have hxm : 0 ≤ x - (a - h) := by linarith
      by_cases h₃ : x ≤ a + h
      · have hxp : x - (a + h) ≤ 0 := by linarith
        have habs : |x - a| = x - a := abs_of_nonneg hxa
        rw [max_eq_left hxm, max_eq_left hxa, max_eq_right hxp, habs]
        rw [max_eq_left (by linarith)]
        ring
      · have hap : a + h < x := lt_of_not_ge h₃
        have hxp : 0 ≤ x - (a + h) := by linarith
        have habs : |x - a| = x - a := abs_of_nonneg hxa
        rw [max_eq_left hxm, max_eq_left hxa, max_eq_left hxp, habs]
        rw [max_eq_right (by linarith)]
        ring

/--
The centered second finite difference of the moving-edge hinge potential is
exactly the horizontal atom measure convolved with the triangular tent kernel.
No limiting derivative is required.
-/
theorem epoch31_edgePotential_secondDifference_is_tent
    {I : Type*} [DecidableEq I]
    (s : Finset I) (f : I → ℝ) (a h : ℝ) (hh : 0 ≤ h) :
    epoch31TentPotential s f (a - h)
      - 2 * epoch31TentPotential s f a
      + epoch31TentPotential s f (a + h)
      = ∑ i ∈ s, max (h - |f i - a|) 0 := by
  classical
  simp only [epoch31TentPotential]
  rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact hinge_second_difference_is_tent (f i) a h hh
