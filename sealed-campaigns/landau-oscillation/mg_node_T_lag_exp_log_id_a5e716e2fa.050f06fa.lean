import Mathlib

theorem mg_node_T_lag_exp_log_id_a5e716e2fa (H : ℝ) (hH : 0 < H) : Real.exp (Real.log H) = H := by
  exact Real.exp_log hH
