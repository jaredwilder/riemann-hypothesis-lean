import Mathlib

theorem mg_node_T_lag_rhs_nonneg_factor_s_4c2e9c1fc4 (H : ℝ) (hH : H < 1) (h0 : 0 < H) : Real.log H < 0 := by
  exact Real.log_neg h0 hH
