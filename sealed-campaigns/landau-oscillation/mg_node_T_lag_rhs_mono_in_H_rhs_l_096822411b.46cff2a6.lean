import Mathlib

theorem mg_node_T_lag_rhs_mono_in_H_rhs_l_096822411b (H : ℝ) (hH : 1 ≤ H) : 0 ≤ Real.log H := by
  exact Real.log_nonneg hH
