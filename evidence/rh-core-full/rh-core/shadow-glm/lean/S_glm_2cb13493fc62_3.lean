import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 0 ≤ x) : (0 : ℝ) ≤ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) := by
  apply Finset.sum_nonneg
  intro n _
  exact SeqAttack_landau_oscillation_T_w0L0_vm_nonneg_0 n

#print axioms check_me
