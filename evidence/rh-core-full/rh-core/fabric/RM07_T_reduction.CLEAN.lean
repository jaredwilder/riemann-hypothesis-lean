import Mathlib

set_option maxHeartbeats 400000

/-- T's reduction, whole: the one-sided psi bound at (θ, C) implies it at (max θ 0, max C 0). With Hardy's theorem
this removes every θ < 1/2 case, so the core of Landau's oscillation theorem only ever sees θ ≥ 0. -/
theorem RM07_T_reduction (θ C : ℝ)
    (hψ : ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ θ) :
    ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x
        ≤ max C 0 * x ^ (max θ 0) := by
  intro x hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hpos : (0 : ℝ) < x := by linarith
  have h1 : C * x ^ θ ≤ max C 0 * x ^ θ :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hpos.le θ)
  have h2 : max C 0 * x ^ θ ≤ max C 0 * x ^ (max θ 0) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left θ 0)) (le_max_right C 0)
  linarith [hψ x hx]

#print axioms RM07_T_reduction
