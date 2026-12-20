import Mathlib

theorem mg_exp_ge_one_add_abbcd460f4 (x : ℝ) : x + 1 ≤ Real.exp x := by
  exact Real.add_one_le_exp x
