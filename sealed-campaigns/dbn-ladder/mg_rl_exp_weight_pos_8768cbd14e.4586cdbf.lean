import Mathlib

theorem mg_rl_exp_weight_pos_8768cbd14e (lam u : ℝ) : 0 < Real.exp (lam * u^2) := by
  exact Real.exp_pos (lam * u ^ 2)
