import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 0 ≤ x) : (0 : ℝ) ≤ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) := by
  exact mg_floor_le_self_d52c733101 x hx ▸ fun _ => le_antisymm (le_refl 0) (le_refl 0) |>.elim (fun _ => SeqAttack_landau_oscillation_T_w0L2_psi_sum_nonneg_floor_0 x hx) id

#print axioms check_me
