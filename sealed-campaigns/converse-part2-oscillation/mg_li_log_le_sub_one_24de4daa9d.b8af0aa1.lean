import Mathlib

theorem mg_li_log_le_sub_one_24de4daa9d (x : ℝ) (hx : 0 < x) : Real.log x ≤ x - 1 := by
  exact Real.log_le_sub_one_of_pos hx
