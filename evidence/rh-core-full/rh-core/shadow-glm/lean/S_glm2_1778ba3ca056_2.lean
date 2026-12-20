import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 ∧ |(2 : ℂ).im| ≤ 0 := by
  exact ⟨SeqAttack_landau_oscillation_T_w0L3_zeta_ne_zero_re_gt_one_0 (by simp), by simp⟩

#print axioms check_me
