import Mathlib



theorem SeqAttack_riemann_hypothesis_T_zeta_zero_strip_on_line_no_zero_on_line_one_w7T2 (t : ℝ) (ht : t ≠ 0) : riemannZeta (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_le_re
  simp
