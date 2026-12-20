import Mathlib

open scoped Real



theorem SeqAttack_landau_oscillation_T_bd_c0_w0P4  : ∑ j ∈ Finset.range 1, ((-1 : ℂ) ^ j * (Nat.choose 0 j : ℂ) / riemannZeta (2 + 2 * (j : ℂ))) = 1 / riemannZeta 2 := by
  intros; simpa using Nat.add_one_mul_choose_eq
