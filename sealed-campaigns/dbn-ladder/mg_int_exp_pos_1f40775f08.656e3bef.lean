import Mathlib

theorem mg_int_exp_pos_1f40775f08 (lam u : ℝ) : 0 < Real.exp (lam * u ^ 4) := by
  exact Real.exp_pos (lam * u ^ 4)
