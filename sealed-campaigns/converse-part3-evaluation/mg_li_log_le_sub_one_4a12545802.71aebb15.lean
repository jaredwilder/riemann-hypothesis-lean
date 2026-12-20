import Mathlib

theorem mg_li_log_le_sub_one_4a12545802  : ∀ x : ℝ, 0 < x → Real.log x ≤ x - 1 := by
  (expose_names; exact Real.log_le_sub_one_of_pos h)
