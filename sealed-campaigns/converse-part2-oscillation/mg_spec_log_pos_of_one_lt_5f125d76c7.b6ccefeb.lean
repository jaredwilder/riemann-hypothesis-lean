import Mathlib

theorem mg_spec_log_pos_of_one_lt_5f125d76c7 (x : ℝ) (hx : 1 < x) : 0 < Real.log x := by
  exact Real.log_pos hx
