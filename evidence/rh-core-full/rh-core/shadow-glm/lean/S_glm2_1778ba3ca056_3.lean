import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 ∧ |(2 : ℂ).im| ≤ 0 := by
  exact ⟨mg_zeta_re_gt_one_ne_zero_49b671602d (by simp), by simp⟩

#print axioms check_me
