import Mathlib

theorem mg_exp_log_roundtrip_62a32af19d (x : ℝ) (hx : 0 < x) : Real.exp (Real.log x) = x := by
  exact Real.exp_log hx
