import Mathlib

theorem mg_spec_exp_add_80dd0b4bcc (a b : ℝ) : Real.exp (a + b) = Real.exp a * Real.exp b := by
  exact Real.exp_add a b
