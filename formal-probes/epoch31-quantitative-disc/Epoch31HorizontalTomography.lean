import Mathlib

set_option autoImplicit false

/-- Finite horizontal hinge / stop-loss potential. -/
def epoch31EdgePotential {I : Type*} (s : Finset I) (f : I → ℝ) (a : ℝ) : ℝ :=
  ∑ i ∈ s, max (f i - a) 0

private theorem hinge_secant_exact_of_gap (x a₁ a₂ : ℝ)
    (h₁₂ : a₁ < a₂) (hgap : x ≤ a₁ ∨ a₂ ≤ x) :
    max (x - a₁) 0 - max (x - a₂) 0 =
      if a₂ ≤ x then a₂ - a₁ else 0 := by
  rcases hgap with hx | hx
  · have hnot : ¬ a₂ ≤ x := by
      intro h
      linarith
    rw [if_neg hnot]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [if_pos hx]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring

/--
If the open edge interval `(a₁,a₂)` contains no horizontal atom, then the
secant drop of the hinge potential is exactly the edge length times the number
of atoms at or to the right of `a₂`.

This is the finite exact reconstruction statement underlying the moving-edge
Littlewood tomography: between kinks, slope is minus the right-tail count.
-/
theorem epoch31_edgePotential_secant_exact_of_gap
    {I : Type*} [DecidableEq I]
    (s : Finset I) (f : I → ℝ) (a₁ a₂ : ℝ)
    (h₁₂ : a₁ < a₂)
    (hgap : ∀ i ∈ s, f i ≤ a₁ ∨ a₂ ≤ f i) :
    epoch31EdgePotential s f a₁ - epoch31EdgePotential s f a₂ =
      (a₂ - a₁) * ((s.filter (fun i => a₂ ≤ f i)).card : ℝ) := by
  classical
  rw [epoch31EdgePotential, epoch31EdgePotential, ← Finset.sum_sub_distrib]
  calc
    (∑ i ∈ s, (max (f i - a₁) 0 - max (f i - a₂) 0))
        = ∑ i ∈ s, (if a₂ ≤ f i then a₂ - a₁ else 0) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact hinge_secant_exact_of_gap (f i) a₁ a₂ h₁₂ (hgap i hi)
    _ = (a₂ - a₁) * ((s.filter (fun i => a₂ ≤ f i)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
          ring
