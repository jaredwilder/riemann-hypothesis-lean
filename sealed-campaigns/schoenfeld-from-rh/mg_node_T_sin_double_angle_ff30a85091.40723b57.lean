import Mathlib

theorem mg_node_T_sin_double_angle_ff30a85091 (x : ℝ) : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := by
  exact Real.sin_two_mul x
