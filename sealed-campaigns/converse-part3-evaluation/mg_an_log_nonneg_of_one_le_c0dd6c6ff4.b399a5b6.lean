import Mathlib

theorem mg_an_log_nonneg_of_one_le_c0dd6c6ff4  : ∀ x : ℝ, 1 ≤ x → 0 ≤ Real.log x := by
  (expose_names; exact Real.log_nonneg h)
