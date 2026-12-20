import Mathlib
open ZetaAsymptotics in
#check @term_tsum
#check @zeta_eq_tsum_one_div_nat_cpow
#check @riemannZeta_eq_tsum_one_div_nat_add_one_cpow
#check @AntitoneOn.integral_le_sum
#check @AntitoneOn.sum_le_integral
#check @ZetaAsymptotics.zeta_limit_aux1
#check @ZetaAsymptotics.term_tsum_of_lt
#check @integral_rpow
#check @integral_Ioi_rpow_of_lt
example (σ : ℝ) (h : 1 < σ) : 1/(σ-1) ≤ (riemannZeta σ).re := by exact?
