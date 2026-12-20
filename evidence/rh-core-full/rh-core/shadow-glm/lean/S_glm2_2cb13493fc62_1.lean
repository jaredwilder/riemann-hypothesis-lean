import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 0 ≤ x) : (0 : ℝ) ≤ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) := by
  exact Finset.sum_nonneg (fun n _ => SeqAttack_landau_oscillation_T_w0L0_vm_nonneg_all_0 n)

#print axioms check_me
